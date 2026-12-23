/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.BrowkinLevel
import AbcDConjecture.Arithmetic.Abcd
import AbcDConjecture.Geometry.General
import Mathlib.Tactic.NormNum.Basic

/-! # The first two Browkin–Brzeziński levels -/

public section

namespace AbcDConjecture

/-- The three- and four-term cases of the Browkin–Brzeziński conjecture (Conjecture 2). -/
theorem browkinBrzezinskiLevel_two_and_three :
    BrowkinBrzezinskiLevel 2 ∧ BrowkinBrzezinskiLevel 3 := by
  constructor
  · intro ε hε
    simpa only [Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, show (2 * 2 - 3 : ℝ) = 1 by norm_num]
      using (zeroSum_exceptionalLocus_threshold_and_radical_bound 2 le_rfl).2.2.2 ε hε
  · intro ε hε
    simpa only [Nat.cast_ofNat, show (2 * 3 - 3 : ℝ) = 3 by norm_num]
      using fourTerm_radical_exponent_sharp.1 ε hε

end AbcDConjecture
