/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Moment conditions for equivariant polarization
-/

@[expose] public section
namespace AbcDConjecture.ABC.Polar

open Fintype

/-- Second and fourth moment conditions on the rows of an integral matrix. -/
structure Moments {I J : Type*} [Fintype I] [Fintype J] (A : I → J → ℤ) : Prop where
  second (v : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) ^ 2 = card I * ∑ j, v j ^ 2
  fourth (v : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) ^ 4 ≤ 3 * (card I : ℝ) * (∑ j, v j ^ 2) ^ 2

/-- Existence of sign matrices satisfying the moment conditions. -/
def SignsStatement : Prop :=
  ∀ Q : ℕ, 2 ≤ Q → (∃ b : ℕ, Q = 2 ^ b) → ∀ (J : Type) [Fintype J] (n : ℕ),
    card J ≤ Q → Q ^ 2 ∣ n →
    ∃ A : Fin n → J → ℤ, (∀ i j, |A i j| = 1) ∧ Moments A

end AbcDConjecture.ABC.Polar
