/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import AbcDConjecture.Transcendence.Arith.Place.Defs

/-!
# Archimedean magnitudes for the product formula

At an infinite place, the coordinates of a tensor have a Euclidean magnitude.
The archimedean contribution is the weighted sum of the logarithms of these magnitudes.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.ExtendedRiemannHypothesis.Price

open AbcDConjecture.Transcendence.Arith NumberField

variable {K : Type} [Field K]

/-- Euclidean magnitude at an infinite place. -/
def archEu {X : Type} (v : InfinitePlace K) (T : X → K) : ℝ :=
  Real.sqrt (∑ᶠ x, v (T x) ^ 2)

/-- The archimedean contribution to the product formula inequality (before
multiplication by the thermal parameter). -/
def arch [NumberField K] {X : Type} (T : X → K) : ℝ :=
  ∑ v, (Place.inf v).weight * Real.log (archEu v T)

end AbcDConjecture.ExtendedRiemannHypothesis.Price
