/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ExtendedRiemannHypothesis.Price.ProductFormula

/-!
# Archimedean height obstruction

`ArchOnly` rules out power decompositions of an integral tensor with both an
archimedean saving on the error and a price saving on the remainder.
-/

@[expose] public section

namespace AbcDConjecture.ExtendedRiemannHypothesis.Price.Height

open AbcDConjecture.Transcendence Tensor

variable {K : Type} [Field K] [NumberField K]

/--
No nonzero integral tensor admits, on every power, an archimedean-small part and a cheaper part,
both with exponential savings of one nat per tensor factor.
-/
def ArchOnly (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
      ¬ ∀ n : ℕ, ∃ E Z, tpow T n = E + Z ∧
        (∀ w, archEu w E ≤ Real.exp (-n)) ∧
        H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - 1))

end AbcDConjecture.ExtendedRiemannHypothesis.Price.Height
