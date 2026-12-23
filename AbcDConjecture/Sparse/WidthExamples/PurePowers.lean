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
public import AbcDConjecture.Sparse.WidthExamples.Simplex
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.IsApply
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Set.Operations
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.ByContra

/-! # The Newton polytope when all pure powers occur -/

namespace AbcDConjecture.Sparse

open scoped BigOperators

/-- In the homogeneous lift used for Remark 2, all pure powers give the full degree simplex. -/
public theorem pure_powers_width {R : Type*} [CommSemiring R]
    {n D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) (f : MvPolynomial (Fin n) R) (hf : f.IsHomogeneous D)
    (hp : ∀ i : Fin n, Finsupp.single i D ∈ f.support) :
    newtonPolytope f =
        convexHull ℝ (Set.range fun i : Fin n ↦ exponentPoint ℝ (Finsupp.single i D)) ∧
    newtonDim f = n - 1 ∧ cornerCount f = n ∧ formWidth f = D ∧
      (cornerCount f * (f.support.card - 1).choose 2 < formWidth f ↔
        n * (f.support.card - 1).choose 2 < D) := by
  let p (i : Fin n) := exponentPoint ℝ (Finsupp.single i D)
  have hDpos : 0 < D := by omega
  have hDreal : 0 < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hdegree {e : Fin n →₀ ℕ} (he : e ∈ f.support) : e.degree = D := by
    simpa only [Finsupp.degree_apply] using (hf.degree_eq_sum_deg_support he).symm
  have hcomb (a : Fin n → ℝ) (j : Fin n) :
      (∑ i, a i • p i) j = a j * (D : ℝ) := by
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [p, exponentPoint, Pi.smul_apply, smul_eq_mul]
    · intro i _ hij
      simp [p, exponentPoint, Pi.smul_apply, Finsupp.single_eq_of_ne hij.symm]
    · simp
  have hpoly : newtonPolytope f = convexHull ℝ (Set.range p) := by
    apply le_antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨e, he, rfl⟩
      apply mem_convexHull_of_exists_fintype (fun i ↦ (e i : ℝ) / D) p
      · exact fun i ↦ div_nonneg (Nat.cast_nonneg _) hDreal.le
      · rw [← Finset.sum_div, ← Nat.cast_sum, ← Finsupp.degree_eq_sum, hdegree he,
          div_self hDreal.ne']
      · exact fun i ↦ Set.mem_range_self i
      · funext j
        exact (hcomb _ j).trans (div_mul_cancel₀ _ hDreal.ne')
    · apply convexHull_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨Finsupp.single i D, hp i, rfl⟩
  have hind : AffineIndependent ℝ p := by
    apply LinearIndependent.affineIndependent
    refine Fintype.linearIndependent_iff.mpr fun a ha j ↦ ?_
    have hj : a j * (D : ℝ) = 0 := (hcomb a j).symm.trans (congrFun ha j)
    exact (mul_eq_zero.mp hj).resolve_right hDreal.ne'
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₁ ≠ i₀ := fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)
  let : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨hdim, hcorners⟩ := newton_simplex_invariants f p hind hpoly
  simp only [Fintype.card_fin] at hdim hcorners
  have hlower (w : Fin n → ℤ) (hw : ¬ ∃ a : ℤ, ∀ i, w i = a) :
      D ≤ weightSpread f.support (Finsupp.weight w) := by
    have hpair : ∃ i j, w j < w i := by
      by_contra! h
      exact hw ⟨w i₀, fun i ↦ le_antisymm (h i i₀) (h i₀ i)⟩
    obtain ⟨i, j, hij⟩ := hpair
    have hmul : (D : ℤ) ≤ (D : ℤ) * (w i - w j) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ w i - w j by omega) (Int.natCast_nonneg D)
    have hdiff : D ≤ (Finsupp.weight w (Finsupp.single i D) -
        Finsupp.weight w (Finsupp.single j D)).toNat := by
      rw [Finsupp.weight_single, Finsupp.weight_single, nsmul_eq_mul, nsmul_eq_mul, ← mul_sub]
      omega
    unfold weightSpread
    exact Finset.le_sup_of_le (hp i) (Finset.le_sup_of_le (hp j) hdiff)
  let w₀ : Fin n → ℤ := Pi.single i₀ 1
  have hw₀ : ¬ ∃ a : ℤ, ∀ i, w₀ i = a := by
    rintro ⟨a, ha⟩
    have h := (ha i₀).trans (ha i₁).symm
    simp [w₀, Pi.single_eq_of_ne hi] at h
  have hupper : weightSpread f.support (Finsupp.weight w₀) ≤ D := by
    unfold weightSpread
    refine Finset.sup_le fun e he ↦ Finset.sup_le fun e' _ ↦ ?_
    have he₀ : e i₀ ≤ D := (Finsupp.le_degree i₀ e).trans_eq (hdegree he)
    simp only [w₀, Finsupp.weight_single_index, nsmul_eq_mul, mul_one]
    omega
  have hwidth : formWidth f = D := by
    unfold formWidth
    have hmem : D ∈ {z : ℕ | ∃ w : Fin n → ℤ, (¬ ∃ a : ℤ, ∀ i, w i = a) ∧
        weightSpread f.support (Finsupp.weight w) = z} :=
      ⟨w₀, hw₀, le_antisymm hupper (hlower w₀ hw₀)⟩
    refine le_antisymm (Nat.sInf_le hmem) ?_
    obtain ⟨w, hw, h⟩ := Nat.sInf_mem ⟨D, hmem⟩
    exact h ▸ hlower w hw
  exact ⟨hpoly, hdim, hcorners, hwidth, by rw [hcorners, hwidth]⟩

end AbcDConjecture.Sparse
