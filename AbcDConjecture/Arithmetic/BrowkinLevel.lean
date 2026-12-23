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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.RingTheory.Radical.NatInt

/-! # The Browkin–Brzeziński level conjecture -/

public section

open scoped BigOperators
open UniqueFactorizationMonoid

namespace AbcDConjecture

/-- The Browkin–Brzeziński estimate at a fixed level `n` (Conjecture 2).
The proved three- and four-term cases do not assume this assertion at other levels. -/
@[expose] def BrowkinBrzezinskiLevel (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : Fin (n + 1) → ℤ, IsPrimitiveRelation Finset.univ x →
    NoVanishingSubsum Finset.univ x → (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) ≤
      C * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ (2 * (n : ℝ) - 3 + ε)

end AbcDConjecture
