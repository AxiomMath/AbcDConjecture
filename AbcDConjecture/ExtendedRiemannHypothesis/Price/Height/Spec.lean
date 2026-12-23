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
# Height inequality with finite-place corrections

On tensor powers, exponentially cheaper corrections at finite places cannot yield size rates of
negative weighted mean when combined with the uncorrected Euclidean norms at the infinite places.
-/

@[expose] public section

namespace AbcDConjecture.ExtendedRiemannHypothesis

open AbcDConjecture.Transcendence Tensor Arith
open Filter

/-- Height obstruction at finite places. `a v` bounds, per tensor
factor, log size of the given tensor power at `v` modulo cheaper
tensors, with a saving `δ` per factor in price. -/
def ColdPrice.height
    {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) (a : s → ℝ) {δ : ℝ}, 0 < δ →
    (∃ᶠ n : ℕ in atTop,
      ∀ v : s, ∃ Z, H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - δ)) ∧
        ∀ x, v.val.abv ((tpow T n - Z) x) ≤ Real.exp (n * a v)) →
    0 ≤ (∑ v : s, v.val.place.weight * a v) + Price.arch T

/-- The tensor-product upper bound for the cold price, with `TP` measured in base two. -/
def ColdPrice.tpUpper {K : Subfield ℂ} (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {L : Layout Plane X} {T : X → K} {p : ℝ},
    TP L (K.subtype ∘ T) p → H.val L T ≤ ↑(p * Real.log 2)

end AbcDConjecture.ExtendedRiemannHypothesis
