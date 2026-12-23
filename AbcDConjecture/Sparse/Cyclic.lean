/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.Newton
public import AbcDConjecture.Sparse.WidthRational.Points
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Finite.Basic
import AbcDConjecture.Sparse.Affine
import AbcDConjecture.Sparse.WidthExamples.CyclicSpread
import AbcDConjecture.Sparse.WidthExamples.Simplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Set.Image
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-! # Remark 2: a cyclic support in the affine plane -/

namespace AbcDConjecture.Sparse

open MvPolynomial

/-- Remark 2. The cyclic trinomial has ambient width `D - 1`, so degree five suffices. -/
public theorem affine_cyclic_width {D : ℕ} (hD : 3 ≤ D) :
    let f : MvPolynomial (Fin 2) ℤ := X 0 ^ (D - 1) * X 1 + X 1 ^ (D - 1) + X 0
    f.support = {Finsupp.single 0 (D - 1) + Finsupp.single 1 1,
      Finsupp.single 1 (D - 1), Finsupp.single 0 1} ∧ f.support.card = 3 ∧
      newtonDim f = 2 ∧ cornerCount f = 3 ∧ polyWidth f = D - 1 ∧
      (cornerCount f * (f.support.card - 1).choose 2 < polyWidth f ↔ 5 ≤ D) ∧
      (5 ≤ D → (rationalPowerPoints f 1).Finite) := by
  classical
  intro f
  let a := D - 1
  have ha : 2 ≤ a := by dsimp [a]; omega
  let e : Fin 3 → (Fin 2 →₀ ℕ) :=
    ![Finsupp.single 0 a + Finsupp.single 1 1, Finsupp.single 1 a, Finsupp.single 0 1]
  let p : Fin 3 → Fin 2 → ℝ := fun i ↦ exponentPoint ℝ (e i)
  -- The rows are the two differences from the third vertex `(1, 0)`.
  let idx := finSuccAboveEquiv (2 : Fin 3)
  let A : Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ p (idx i) -ᵥ p 2
  have hi0 : (idx 0).val = (0 : Fin 3) := rfl
  have hi1 : (idx 1).val = (1 : Fin 3) := rfl
  have hdet : A.det ≠ 0 := by
    have ha₁ : 1 ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
    have hprod : 0 ≤ ((a : ℝ) - 1) * a :=
      mul_nonneg (sub_nonneg.mpr ha₁) (zero_le_one.trans ha₁)
    have hpos : 0 < ((a : ℝ) - 1) * a + 1 := add_pos_of_nonneg_of_pos hprod zero_lt_one
    rw [Matrix.det_fin_two]
    simpa [A, hi0, hi1, p, e, exponentPoint, vsub_eq_sub] using hpos.ne'
  have hp : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ p 2]
    simpa [A, Function.comp_def] using
      (Matrix.linearIndependent_rows_of_det_ne_zero hdet).comp idx.symm idx.symm.injective
  have he : Function.Injective e := fun _ _ hij ↦ hp.injective (congrArg (exponentPoint ℝ) hij)
  have hf : f = ∑ i : Fin 3, monomial (e i) (1 : ℤ) := by
    rw [Fin.sum_univ_three]
    simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, monomial_add_single, pow_one, ← X_pow_eq_monomial]
    rfl
  have hs : f.support = Finset.univ.image e := by
    ext b
    rw [hf, mem_support_iff, coeff_sum, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, coeff_monomial]
    constructor
    · contrapose!
      intro hb
      simp [hb]
    · rintro ⟨i, rfl⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [he.ne hj]
      · simp
  have hsupport : f.support = {e 0, e 1, e 2} := by
    ext b
    rw [hs, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hm : f.support.card = 3 := by
    rw [hs, Finset.card_image_of_injective _ he]
    rfl
  have hpoly : newtonPolytope f = convexHull ℝ (Set.range p) := by
    rw [newtonPolytope, hs, Finset.coe_image, Finset.coe_univ, Set.image_image, Set.image_univ]
  obtain ⟨hdim, hcorners⟩ := newton_simplex_invariants f p hp hpoly
  have hmem (i : Fin 3) : e i ∈ f.support := by
    rw [hs]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hweight (w : Fin 2 → ℤ) (i : Fin 3) :
      Finsupp.weight w (e i) = ![(a : ℤ) * w 0 + w 1, (a : ℤ) * w 1, w 0] i := by
    fin_cases i <;> simp [e, Finsupp.weight_single]
  have hspread (w : Fin 2 → ℤ) (hw : w ≠ 0) : a ≤ weightSpread f.support (Finsupp.weight w) := by
    have hw' : ¬ (w 0 = w 1 ∧ w 1 = 0) := by
      rintro ⟨h01, h1⟩
      apply hw
      funext i
      fin_cases i
      · exact h01.trans h1
      · exact h1
    obtain ⟨i, j, hij⟩ := cyclic_spread_bounds (a := (a : ℤ)) (by exact_mod_cast ha) hw'
    simp only [add_zero, mul_zero, zero_add, ← hweight] at hij
    have hle : a ≤ (Finsupp.weight w (e i) - Finsupp.weight w (e j)).toNat := by omega
    refine hle.trans (Finset.le_sup_of_le (hmem i) ?_)
    exact Finset.le_sup (f := fun b ↦ (Finsupp.weight w (e i) - Finsupp.weight w b).toNat) (hmem j)
  let w₀ : Fin 2 → ℤ := Pi.single 0 1
  have hw₀ : w₀ ≠ 0 := by
    intro h
    have hz := congrFun h 0
    simp [w₀] at hz
  have hweight₀ (i : Fin 3) : 0 ≤ Finsupp.weight w₀ (e i) ∧ Finsupp.weight w₀ (e i) ≤ a := by
    have ha₁ : 1 ≤ (a : ℤ) := by omega
    rw [hweight]
    fin_cases i <;> simp [w₀, ha₁]
  have hspread₀ : weightSpread f.support (Finsupp.weight w₀) ≤ a := by
    apply Finset.sup_le
    intro b hb
    apply Finset.sup_le
    intro b' hb'
    rw [hs] at hb hb'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb'
    have hi := (hweight₀ i).2
    have hj := (hweight₀ j).1
    omega
  have hatt : a ∈ {z : ℕ | ∃ w : Fin 2 → ℤ,
      w ≠ 0 ∧ weightSpread f.support (Finsupp.weight w) = z} :=
    ⟨w₀, hw₀, le_antisymm hspread₀ (hspread w₀ hw₀)⟩
  have hwidth : polyWidth f = D - 1 := by
    apply le_antisymm (Nat.sInf_le hatt)
    obtain ⟨w, hw, hval⟩ := Nat.sInf_mem ⟨a, hatt⟩
    exact hval ▸ hspread w hw
  have hthreshold : cornerCount f * (f.support.card - 1).choose 2 < polyWidth f ↔ 5 ≤ D := by
    rw [hcorners, hm, hwidth]
    change 3 < D - 1 ↔ 5 ≤ D
    omega
  refine ⟨hsupport, hm, hdim, hcorners, hwidth, hthreshold, fun h ↦ ?_⟩
  simpa only [rationalPowerPoints, pow_one] using
    finite_affine_sparse_zeros f hm.ge hdim (hthreshold.mpr h)

end AbcDConjecture.Sparse
