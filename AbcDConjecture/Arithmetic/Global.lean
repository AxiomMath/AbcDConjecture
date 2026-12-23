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
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.Geometry.General

/-! # The global integer height bound -/

public section

open scoped BigOperators
open UniqueFactorizationMonoid

namespace AbcDConjecture

/-- The maximum coordinate of a primitive zero sum with no vanishing proper subsum
is bounded by the radical to the exponent `n.choose 2 + ε` (Theorem 1). -/
theorem global_integer_radical_bound (n : ℕ) (hn : 2 ≤ n)
    (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1) :
    ∃ C : ℝ, ∀ x : Fin (n + 1) → ℤ, IsPrimitiveRelation Finset.univ x →
      NoVanishingSubsum Finset.univ x → (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) ≤
        C * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ ((n.choose 2 : ℝ) + ε) :=
  (zeroSum_exceptionalLocus_threshold_and_radical_bound n hn).2.2.2 ε hε.1

end AbcDConjecture
