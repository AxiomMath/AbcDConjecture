/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Abstract
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Defs
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.ProductFormula
public import AbcDConjecture.Transcendence.Arith.Gauge.Defs
public import AbcDConjecture.Transcendence.Arith.Gauge.NF
public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import AbcDConjecture.Transcendence.Tensor.Flat.Defs
public import AbcDConjecture.Transcendence.Tensor.Layout
public import AbcDConjecture.Transcendence.Tensor.Price
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Height and placewise choice for a single price
-/

@[expose] public section

namespace AbcDConjecture.ABC.HeightPrice

open AbcDConjecture.Transcendence.Tensor AbcDConjecture.Transcendence.Arith
open AbcDConjecture.ExtendedRiemannHypothesis Real

variable {K : Type} [Field K] [NumberField K]

/-- Variant of `prices:menu`, with the size assumptions in terms of given
entry bounds. Simplified (weaker) dependence of price toll on the saving
fraction; no need to assume the family of decompositions is finite. -/
def Menu (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {s : Finset Plane} {L : Layout Plane X} {T : X → K}
    {ζ h p : ℝ} {a : Place K → ℝ},
    s.Nonempty → L.supp ⊆ s →
    0 < ζ → ζ ≤ 1 → 16 ≤ ζ * h → log (Nat.card X) ≤ ζ * h / 8 →
    Gauge.Light a →
    Gauge.mean a ≤ -ζ * h / 2 →
    (∀ (v : Place K) x, v.abv (T x) ≤ exp (Gauge.arch v (10 * h))) →
    (∀ (v : Place K), ∃ Y, H.val L Y ≤ ↑p ∧ ∀ x, v.abv ((T - Y) x) ≤ exp (a v)) →
    H.val L T ≤ ↑(p + (Flat.width s + 1) * 300 / ζ)

/-- Price input. Every number field is allowed. -/
def HasPrice : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ H : ColdPrice K, Menu H ∧ H.ProductFormulaAt (RingHom.id K)

end AbcDConjecture.ABC.HeightPrice
