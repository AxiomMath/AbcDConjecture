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
public import AbcDConjecture.Transcendence.Tensor.Flat.Defs

/-!
# Prices on the plane

A plane price uses the Gaussian mean width. A cold price uses the trivial absolute value
and its value is homogeneous in the positions of the tensor sites.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.ExtendedRiemannHypothesis

open AbcDConjecture.Transcendence.Tensor

/-- Price on the plane. -/
abbrev PlanePrice {K : Type} [Field K] (v : AbsoluteValue K ℝ) := Price Flat.width v

open Classical in
/-- Cold plane price, homogeneous in position. -/
structure ColdPrice (K : Type) [Field K]
    extends Price Flat.width (AbsoluteValue.trivial : AbsoluteValue K ℝ) where
  hom {X : Type} [Finite X] (L : Layout Plane X) (T) {a : ℝ} (ha : 0 < a) :
    val (L.map (a • ·)) T = scaleBot a (val L T)

end AbcDConjecture.ExtendedRiemannHypothesis
