/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SDiff

/-! # Zero sums with one exceptional sign -/

open scoped BigOperators

namespace AbcDConjecture.Examples

/-- If a finite family sums to zero and all but possibly one entry are positive,
then no nonempty proper subset of the indices sums to zero. -/
public theorem noVanishingSubsum_of_pos_except
    {ι M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    (J : Finset ι) (x : ι → M) (j : ι) (hsum : ∑ i ∈ J, x i = 0)
    (hpos : ∀ i ∈ J, i ≠ j → 0 < x i) : NoVanishingSubsum J x := by
  classical
  have sum_pos {s : Finset ι} (hsub : s ⊆ J) (hs : s.Nonempty) (hj : j ∉ s) :
      0 < ∑ i ∈ s, x i := by
    have hx (i : ι) (hi : i ∈ s) : 0 < x i :=
      hpos i (hsub hi) (fun e ↦ hj (e ▸ hi))
    obtain ⟨i, hi⟩ := hs
    exact (Finset.sum_pos_iff_of_nonneg (fun k hk ↦ (hx k hk).le)).mpr ⟨i, hi, hx i hi⟩
  intro s hs hproper hzero
  by_cases hj : j ∈ s
  · have ht : (J \ s).Nonempty := Finset.sdiff_nonempty.mpr hproper.not_ge
    have hpos' := sum_pos Finset.sdiff_subset ht (fun h ↦ (Finset.mem_sdiff.mp h).2 hj)
    have hcomp := Finset.sum_sdiff (f := x) hproper.le
    rw [hzero, add_zero, hsum] at hcomp
    exact hpos'.ne' hcomp
  · exact (sum_pos hproper.le hs hj).ne' hzero

end AbcDConjecture.Examples
