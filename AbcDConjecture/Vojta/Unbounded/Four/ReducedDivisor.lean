/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Data.Finsupp.Indicator
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor

/-! # Divisor of a finite set of distinct places

The reduced divisor on `s` is `Finsupp.indicator s (fun _ _ ↦ (1 : ℤ))`.
-/

namespace AbcDConjecture.Vojta.Unbounded.Four

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (s : Finset (Place k F))

/-- The support of the divisor of distinct places is the original finite set. -/
@[simp] public lemma support_indicator_one :
    (Finsupp.indicator s fun _ _ ↦ (1 : ℤ)).support = s := by
  refine Finset.Subset.antisymm (Finsupp.support_indicator_subset s _) fun P hP ↦ ?_
  rw [Finsupp.mem_support_iff, Finsupp.indicator_of_mem hP]
  exact one_ne_zero

/-- A reduced divisor is effective. -/
public lemma indicator_one_nonneg : 0 ≤ Finsupp.indicator s (fun _ _ ↦ (1 : ℤ)) := by
  classical
  intro P
  by_cases hP : P ∈ s <;> simp [Finsupp.indicator_apply, hP]

/-- The degree of the divisor of distinct places is the number of places. -/
@[simp] public lemma deg_indicator_one :
    deg (Finsupp.indicator s (fun _ _ ↦ (1 : ℤ))) = s.card := by
  simp [Finsupp.indicator_eq_sum_single]

end AbcDConjecture.Vojta.Unbounded.Four
