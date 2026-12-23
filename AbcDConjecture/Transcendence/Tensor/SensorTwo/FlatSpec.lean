/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Tensor.SensorTwo.Spec

/-! # Relating the sensor target condition to flat prices

`FlatBound` bounds the supremum of plane prices on the target by the width formula.
This yields the sensor inequality with the target priced by that supremum.

## Flat price axioms

Prices are in exponential units, `ρ = 2^h` for logarithmic price `h`. Since each ordinary flat
log-price satisfies `h(Y) ≤ s.price`, their supremum is bounded by `s.price` as well.

1. Format is given by a planar layout. These are exactly arrays with
   indices distributed to sites, allowing grouping and trivial factors.
   We use only nonempty finite formats. See `Layout`, and
   `Layout.legEquivOn` for equivalence with product over sites (layout
   support is finite). For any finite set of at least two sites,
   formats supported there, including when sites aren't used, are priced
   compatibly by one spectral point: `ρ^(1/a)` where `a > 0` is fixed
   per site set. These prices satisfy the following laws:
   - `ρ` zero on zero.
   - Multiplicativity of `ρ` for finite tensor products. (Equivalently
     multiplicativity of `ρ^(1/a)` on each fixed site set, since
     powers respect products and `a > 0`; empty tensor product is a
     nonzero simple tensor of spectral value one.)
   - Monotonicity of `ρ` under local linear maps. The product of matrices
     at sites is precisely `Layout.Res`: see `Layout.Pure.factor_nonempty`
     for representing any pure kernel on a chosen nonempty finite site set
     containing layout supports by local factors there.
     This axiom also builds in compatibility with grouping and trivial
     factors: mutually restrictive arrays must have the same price.
   - Additivity of `ρ^(1/a)` for direct sums on this site set. We ask it
     just for nonempty finite families of tensors with common layout.
     To take that direct sum we append a summand label to every site of
     the site set; all labels have to agree.
2. Binary wire has `ρ = 2^distance`. This includes coincident endpoints,
   then just a nonzero one-site tensor.

Ordinary flat prices satisfy these laws.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Tensor.SensorTwo

open Classical in
def blockTensor (s : Finset Plane) {I X : Type} [Fintype I] (t : I → X → ℂ)
    (p : X × (↥s → I)) : ℂ :=
  ∑ i, if p.2 = (fun _ => i) then t i p.1 else 0

/-- Weak flat price in exponential units. Values outside nonempty finite
formats don't matter. -/
structure FlatTest where
  ρ {X : Type} (L : Layout Plane X) (t : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (t) : 0 ≤ ρ L t
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {t u} :
    L.Res t M u → ρ M u ≤ ρ L t
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (t) :
    ρ (Layout.pi L) (tpi t) = ∏ i, ρ (L i) (t i)
  directSum (s : Finset Plane) (hs : 2 ≤ s.card) :
    ∃ a : ℝ, 0 < a ∧ ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X),
      L.supp ⊆ s → ∀ {I : Type} [Fintype I] [Nonempty I] (t : I → X → ℂ),
        ρ (L.prod (Layout.shared Subtype.val I)) (blockTensor s t) ^ a⁻¹ =
          ∑ i, ρ L (t i) ^ a⁻¹
  bit (x y : Plane) :
    ρ (Layout.wire x y Bool) (wire Bool ℂ) = (2:ℝ) ^ dist x y

/-- The width-formula price bounds every flat price on the sensor target and therefore also their
supremum. -/
def FlatBound : Prop :=
  ∀ (p : Levels), p.Valid → ∀ (s : Shape p) (h : FlatTest),
    h.ρ (Layout.pi fun I =>
      Layout.shared (fun i : Leg I => point p.γ i.val) (s.Symbol I))
      s.Y ≤ 2 ^ s.price

end AbcDConjecture.Transcendence.Tensor.SensorTwo
