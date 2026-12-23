/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Polar.Moments
public import AbcDConjecture.ABC.Polar.Retraction
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Retractions for systems of linear forms
-/

@[expose] public section
namespace AbcDConjecture.ABC.Polar

open Fintype Filter

/-- Basic simultaneous retraction for linear forms modulo all large
primes. Also records that the columns of `A` are independent mod `p`. -/
def LineRetractionStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [DecidableEq J]
    {A : I → J → ℤ}, Moments A →
    ∀ {q : ℕ}, 2 ≤ q →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∃ b : J → I → ZMod p, ∀ j l,
        ∑ i, b j i * (A i l : ZMod p) = if j = l then 1 else 0) ∧
      Nonempty (LineRetraction (fun i j ↦ (A i j : ZMod p)) (card I * q / 10000) q)

end AbcDConjecture.ABC.Polar
