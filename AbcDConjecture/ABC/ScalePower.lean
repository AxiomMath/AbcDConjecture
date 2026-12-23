/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Scale
import AbcDConjecture.ABC.ScaleBounds
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# Comparing powers at the master scale
-/

public section

namespace AbcDConjecture.ABC.Scale

/-- One step in the exponent absorbs any coefficient at most `10 ^ 10`. -/
theorem mul_power_le (σ : Scale) {c : ℝ} {a b : ℕ} (hc : c ≤ 10 ^ 10) (hab : a < b) :
    c * σ.S ^ a ≤ σ.S ^ b := by
  calc
    _ ≤ σ.S * σ.S ^ a := mul_le_mul_of_nonneg_right (hc.trans σ.hS) (pow_nonneg σ.S_pos.le _)
    _ = σ.S ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ σ.S ^ b := pow_le_pow_right₀ σ.S_gt_one.le hab

end AbcDConjecture.ABC.Scale
