/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Basic.Real.Basic

/-! # Sums of a fixed number of unit fractions -/

public section

namespace AbcDConjecture

/-- Real sums of unit fractions, one for each index, with positive integer denominators. -/
@[expose] def unitFractionSums (ι : Type*) [Fintype ι] :
    Set ℝ := {a | ∃ q : ι → ℕ, (∀ i, 0 < q i) ∧ (∑ i, ((q i : ℝ)⁻¹)) = a}

end AbcDConjecture
