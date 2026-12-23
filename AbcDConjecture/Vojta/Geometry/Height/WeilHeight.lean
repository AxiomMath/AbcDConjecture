/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Height.AdelicBound
public import AbcDConjecture.Transcendence.Geo.Point.Local
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Absolute logarithmic Weil heights on scheme points

A local metric records the price of the chosen stalkwise basis at every place. Near a center,
changing to a local unit frame recovers the log absolute value up to an adelic bound. A Weil
height on the underlying scheme is uniformly close, at all number-field points, to the weighted
sum of these prices. No existence or uniqueness axiom for metrics is used in the definition.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Filter Topology AbcDConjecture.Transcendence.Arith
open AbcDConjecture.AlgebraicGeometry.Scheme (pt Line Raw RegAt)

namespace AbcDConjecture.Vojta.Geometry

variable {X : Scheme.{0}}

/-- A center is a topological limit at which regular germs have an adelic upper bound, and
units are detected by the existence of an adelic lower bound. -/
structure IsCenter {ι : Type} (u : Ultrafilter ι) {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (x : ∀ i, pt X (F i)) (v : ∀ i, Place (F i)) (c : X) : Prop where
  support : Tendsto (fun i => (x i).support) u (𝓝 c)
  upper {s : Raw X} (hs : RegAt X c s) :
    ∃ C : PlaceBound, ∀ᶠ i in u, (v i).abv ((x i).eval s) ≤ Real.exp (C (v i).base)
  unit_iff {s : Raw X} (hs : RegAt X c s) : IsUnit (s c) ↔
    ∃ C : PlaceBound, ∀ᶠ i in u, Real.exp (-(C (v i).base)) ≤ (v i).abv ((x i).eval s)

/-- Local prices for the stalk frames of a line bundle, compatible with regular unit frames. -/
structure HeightMetric (L : Line X) where
  price {F : Type} [Field F] [NumberField F] : pt X F → Place F → ℝ
  frame {ι : Type} {u : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] {x : ∀ i, pt X (F i)} {v : ∀ i, Place (F i)} {c : X}
    (h : IsCenter u x v c) {s : Raw X} (hs : L.RegAt c s) (hs' : IsUnit (s c)) :
    AdNear u v (fun i => price (x i) (v i)) (fun i => Real.log ((v i).abv ((x i).eval s)))

/-- Sum of the local prices with weights the local degrees divided by the absolute degree. -/
def HeightMetric.height {L : Line X} (m : HeightMetric L)
    {F : Type} [Field F] [NumberField F] (x : pt X F) : ℝ :=
  ∑ᶠ v : Place F, v.weight * m.price x v

/-- An absolute logarithmic Weil height for a framed line, defined on scheme points. -/
def IsWeil (L : Line X) (h : X → ℝ) : Prop :=
  ∃ (m : HeightMetric L) (C : ℝ), ∀ {F : Type} [Field F] [NumberField F] (x : pt X F),
    |h x.support - m.height x| ≤ C

end AbcDConjecture.Vojta.Geometry
