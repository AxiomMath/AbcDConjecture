/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.FieldTerms
import AbcDConjecture.ABC.LogRootDiscriminant
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Lower bounds on the cost of the base number field -/

public section

namespace AbcDConjecture.Vojta.Unbounded

variable (F : Type*) [Field F] [NumberField F]

/-- A nonnegative exponent gives a field cost at least one. -/
lemma one_le_cost {u : ℝ} (hu : 0 ≤ u) : 1 ≤ cost u F := by
  rw [cost_eq_discr]
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).succ_le) hu)
    (le_add_of_nonneg_right (ABC.logRootDiscriminant_nonneg F))

/-- The field cost is positive even for a negative exponent. -/
lemma cost_pos (u : ℝ) : 0 < cost u F := by
  rw [cost_eq_discr]
  exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Module.finrank_pos) u)
    (lt_add_of_pos_of_le zero_lt_one (ABC.logRootDiscriminant_nonneg F))

end AbcDConjecture.Vojta.Unbounded
