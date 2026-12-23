/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Transcendence.Arith.AlgHeight.Operations
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import AbcDConjecture.Transcendence.Arith.AlgHeight.Roots
import AbcDConjecture.Transcendence.Arith.Place.Budget
import AbcDConjecture.Transcendence.Arith.AlgHeight.Basic
import AbcDConjecture.Transcendence.Arith.AlgHeight.Int
import AbcDConjecture.Transcendence.Shared.MvPolynomial.Support
import AbcDConjecture.Transcendence.Shared.MvPolynomial.Norm
import AbcDConjecture.Transcendence.Shared.MvPolynomial.CoeffsSubring
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.NumberTheory.Height.NumberField

/-!
# Height and size of multivariate polynomials

* `MvSize`: bound on degree, degree of the coefficient field, and
  joint affine height.
* Height of a product.
* Size of a determinant (entries with a common coefficient pool).
* From individual to joint sizes.
* Basic evaluation upper bound.
* Integer version `IntMvSize`.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Arith

open MvPolynomial Real

variable {ι κ τ : Type*}

lemma finiteRange_mvCoeff {R : Type*} [CommSemiring R] (f : MvPolynomial ι R) :
    (Set.range f.coeff).Finite :=
  (AddMonoidAlgebra.coeff f).finite_range

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

@[mk_iff mvSize_iff] structure MvSize (d e h : ℝ) (f : MvPolynomial ι K) : Prop where
  deg : f.totalDegree ≤ d
  extDeg : jointDegree f.coeff ≤ e
  height : affineHeight f.coeff ≤ h

lemma MvSize.mono {d e h d' e' h' : ℝ} {f : MvPolynomial ι K}
    (hf : MvSize d e h f) (hd : d ≤ d') (he : e ≤ e') (hh : h ≤ h') :
    MvSize d' e' h' f :=
  ⟨hf.deg.trans hd, hf.extDeg.trans he, hf.height.trans hh⟩

variable [Algebra.IsAlgebraic ℚ K]

/-! ## Reindexing -/

lemma affineHeight_le_allow_zero {x : κ → K} {y : ι → K} (hx : (Set.range x).Finite)
    (h : ∀ i, y i ∈ insert 0 (Set.range x)) :
    affineHeight y ≤ affineHeight x := by
  refine (Emb.budget_logsAff hx).aff ?_
  intro v i
  rcases h i with h | ⟨j, h⟩
  · rw [h, map_zero]; exact (exp_pos _).le
  · rw [← h]
    exact v.abv_le_exp_logsAff hx j

lemma jointDegree_le_allow_zero {x : κ → K} {y : ι → K} (hx : (Set.range x).Finite)
    (h : ∀ i, y i ∈ insert 0 (Set.range x)) :
    jointDegree y ≤ jointDegree x := by
  refine jointDegree_mono hx fun i ↦ ?_
  rcases h i with h | ⟨j, h⟩
  · rw [h]
    exact zero_mem _
  · rw [← h]
    exact mem_jointField x j

namespace MvSize

variable {d e h : ℝ} {f : MvPolynomial ι K}

lemma select (hf : MvSize d e h f) {g : MvPolynomial κ K}
    (hd : g.totalDegree ≤ d) (hs : ∀ i, g.coeff i ∈ insert 0 (Set.range f.coeff)) :
    MvSize d e h g :=
  ⟨hd, (Nat.cast_le.mpr (jointDegree_le_allow_zero (finiteRange_mvCoeff f) hs)).trans hf.extDeg,
    (affineHeight_le_allow_zero (finiteRange_mvCoeff f) hs).trans hf.height⟩

lemma var (i : ι) : MvSize 1 1 0 (X i : MvPolynomial ι K) := by
  classical
  let y : Unit → K := 1
  have h (j : ι →₀ ℕ) :
      AddMonoidAlgebra.coeff (X i : MvPolynomial ι K) j ∈ insert 0 (Set.range y) := by
    rw [coeff_X]
    split
    · exact .inr ⟨(), rfl⟩
    · exact .inl rfl
  exact ⟨by simp, (Nat.cast_le.mpr (jointDegree_le_allow_zero (Set.finite_range y) h)).trans
    (by simp [y]),
    (affineHeight_le_allow_zero (Set.finite_range y) h).trans (by simp [y])⟩

end MvSize

lemma jointDegree_sub_le {x y : ι → K} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    jointDegree (fun i ↦ x i - y i) ≤ jointDegree x * jointDegree y := by
  refine le_trans (jointDegree_mono (finiteRange_sumElim hx hy) ?_) (jointDegree_sumElim_le ..)
  intro i
  exact sub_mem (mem_jointField (Sum.elim x y) (.inl i)) (mem_jointField (Sum.elim x y) (.inr i))

lemma MvSize.sub {d e e' h h' : ℝ} {f g : MvPolynomial ι K}
    (hf : MvSize d e h f) (hg : MvSize d e' h' g) :
    MvSize d (e * e') (log 2 + (h + h')) (f - g) := by
  have p := finiteRange_mvCoeff f
  have q := finiteRange_mvCoeff g
  have he : 0 ≤ e := (Nat.cast_nonneg _).trans hf.extDeg
  constructor
  · refine (Nat.cast_le.mpr (totalDegree_sub ..)).trans ?_
    rw [Nat.cast_max]
    exact max_le hf.deg hg.deg
  · change (jointDegree (fun i => AddMonoidAlgebra.coeff (f - g) i) : ℝ) ≤ _
    simp_rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    refine (Nat.cast_le.mpr (jointDegree_sub_le p q)).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul hf.extDeg hg.extDeg (Nat.cast_nonneg _) he
  · change affineHeight (fun i => AddMonoidAlgebra.coeff (f - g) i) ≤ _
    simp_rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    exact (affineHeight_sub_le p q).trans (add_le_add le_rfl (add_le_add hf.height hg.height))

/-! ## Products -/

lemma cast_totalDegree_prod_le {R : Type*} [CommSemiring R] {d : ℝ}
    {s : Finset κ} {f : κ → MvPolynomial ι R} (hd : ∀ j ∈ s, (f j).totalDegree ≤ d) :
    (∏ j ∈ s, f j).totalDegree ≤ s.card * d := by
  refine (Nat.cast_le.mpr (totalDegree_finsetProd ..)).trans ?_
  rw [Nat.cast_sum, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ hd

/-! ## Determinants -/

section

variable [Fintype κ] [DecidableEq κ]

lemma cast_totalDegree_det_le {R : Type*} [CommRing R]
    {A : Matrix κ κ (MvPolynomial ι R)} {d : ℝ} (hd : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ Fintype.card κ * d := by
  rw [Matrix.det_apply]
  refine (Nat.cast_le.mpr (totalDegree_finsetSum ..)).trans ?_
  obtain ⟨σ, _, he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun σ : Equiv.Perm κ ↦ totalDegree (σ.sign • ∏ i, A (σ i) i))
  rw [he]
  have hb := cast_totalDegree_prod_le (s := Finset.univ) (fun i _ ↦ hd (σ i) i)
  rcases Int.units_eq_one_or σ.sign with h | h <;> simpa [h] using hb

end

/-! ## Individual bounds -/

/-! ## Evaluation upper bounds -/

/-! ## Integer coefficients -/

structure IntMvSize (d h : ℝ) (f : MvPolynomial ι ℤ) : Prop where
  deg : f.totalDegree ≤ d
  coeff (i) : ‖f.coeff i‖ ≤ exp h

namespace IntMvSize

lemma mono {d h d' h' : ℝ} {f : MvPolynomial ι ℤ}
    (hf : IntMvSize d h f) (hd : d ≤ d') (hh : h ≤ h') : IntMvSize d' h' f :=
  ⟨hf.deg.trans hd, fun i ↦ (hf.coeff i).trans (exp_le_exp.mpr hh)⟩

end IntMvSize

end AbcDConjecture.Transcendence.Arith
