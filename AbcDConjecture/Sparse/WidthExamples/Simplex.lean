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
public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.SetTheory.Cardinal.Finite

/-! # Invariants of a Newton simplex -/

namespace AbcDConjecture.Sparse

open scoped BigOperators

/-- A Newton simplex has one corner per vertex and dimension one less. -/
public theorem newton_simplex_invariants
    {ι R J : Type*} [CommSemiring R] [Fintype J] [Nonempty J]
    (f : MvPolynomial ι R) (p : J → ι → ℝ) (hp : AffineIndependent ℝ p)
    (hpoly : newtonPolytope f = convexHull ℝ (Set.range p)) :
    newtonDim f = Fintype.card J - 1 ∧ cornerCount f = Fintype.card J := by
  classical
  constructor
  · rw [newtonDim, hpoly, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
      ← hp.finrank_vectorSpan_add_one, Nat.add_sub_cancel]
  -- Extend each convex combination by zero to obtain weights on all of `J`.
  have hbary (x : ι → ℝ) (hx : x ∈ convexHull ℝ (Set.range p)) :
      ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ (∑ j, w j • p j) = x := by
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hw, hsum, hx⟩ := hx
    have hsum' : (∑ j, (s : Set J).indicator w j) = 1 :=
      (Finset.sum_indicator_subset w s.subset_univ).trans hsum
    refine ⟨(s : Set J).indicator w, ?_, hsum', ?_⟩
    · intro j
      by_cases hj : j ∈ s <;> simp [hj, hw j]
    · rw [← Finset.affineCombination_eq_linear_combination _ _ _ hsum',
        ← Finset.affineCombination_indicator_subset w p s.subset_univ]
      exact hx
  have hext : (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p := by
    refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
    rintro _ ⟨i, rfl⟩
    refine mem_extremePoints_iff_left.mpr ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, ?_⟩
    intro x hx y hy hseg
    obtain ⟨w, hw, hws, hwx⟩ := hbary x hx
    obtain ⟨z, hz, hzs, hzy⟩ := hbary y hy
    obtain ⟨a, b, ha, hb, hab, hxy⟩ := hseg
    let c : J → ℝ := fun j ↦ a * w j + b * z j
    let δ : J → ℝ := fun j ↦ if j = i then 1 else 0
    have hcs : (∑ j, c j) = 1 := by
      simp only [c, Finset.sum_add_distrib, ← Finset.mul_sum, hws, hzs, mul_one, hab]
    have hδs : (∑ j, δ j) = 1 := by simp [δ]
    have hδp : Finset.univ.affineCombination ℝ p δ = p i :=
      Finset.univ.affineCombination_of_eq_one_of_eq_zero δ p (Finset.mem_univ i)
        (by simp [δ]) (fun j _ hj ↦ by simp [δ, hj])
    -- Both weight vectors represent `p i`, so affine independence identifies them.
    have hcδ : c = δ := by
      apply (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ p).mp hp c δ hcs hδs
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hcs, hδp]
      simp_rw [c, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hwx, hzy]
      exact hxy
    have hw0 (j : J) (hj : j ≠ i) : w j = 0 := by
      have hzero : a * w j + b * z j = 0 := by
        simpa [c, δ, hj] using congrFun hcδ j
      have hprod : a * w j = 0 :=
        ((add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (hw j))
          (mul_nonneg hb.le (hz j))).mp hzero).1
      exact (mul_eq_zero.mp hprod).resolve_left ha.ne'
    have hwi : w i = 1 := (Fintype.sum_eq_single i hw0).symm.trans hws
    rw [← hwx, Fintype.sum_eq_single i (fun j hj ↦ by rw [hw0 j hj, zero_smul]), hwi, one_smul]
  rw [cornerCount, hpoly, hext, Set.ncard_range_of_injective hp.injective,
    Nat.card_eq_fintype_card]

end AbcDConjecture.Sparse
