/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Extended.Weights
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators

/-! # The triangular weight cap preceding Conjecture 3 -/

namespace AbcDConjecture.Extended

/-- The prime-weight cap preceding Conjecture 3 extends to arbitrary integer orders. -/
public theorem weight_bounds {n : ℕ} (d : Fin (n + 1) → ℤ) :
    0 ≤ weight d ∧ weight d ≤ n.choose 2 := by
  refine ⟨Nat.zero_le _, ?_⟩
  calc
    weight d ≤ ∑ j : Fin n, j.val := by
      unfold weight
      refine Finset.sum_le_sum fun j _ ↦ ?_
      refine Finset.inf'_le_of_le _ (Finset.mem_univ (Fin.last j.val)) ?_
      change (d (Tuple.sort d j.succ) - d (Tuple.sort d j.succ)).toNat + j.val ≤ j.val
      rw [sub_self, Int.toNat_zero, zero_add]
    _ = n.choose 2 := by
      rw [Nat.choose_two_right, ← Finset.sum_range_id]
      exact Fin.sum_univ_eq_sum_range id n

end AbcDConjecture.Extended
