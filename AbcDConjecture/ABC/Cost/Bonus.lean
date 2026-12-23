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
public import AbcDConjecture.Transcendence.Tensor.Flat.Defs
public import AbcDConjecture.Transcendence.Tensor.Layout
public import AbcDConjecture.Transcendence.Tensor.Price
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.WithBot

/-!
# Partial direct sum bonus
-/

@[expose] public section

namespace AbcDConjecture.ABC.Cost

open AbcDConjecture.Transcendence.Tensor AbcDConjecture.ExtendedRiemannHypothesis

/-- For tensors supported on sites `s`, directness already at `cs` guarantees
a lower price bound using the width of `cs`, given a common lower bound on block prices. -/
def Bonus (s cs : Finset Plane) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    {I X : Type} [Fintype I] [Nonempty I] [Finite X]
    {L : Layout Plane X} {t : I → X → K} {b : ℝ},
    L.supp ⊆ s → IsBlock cs L t →
    (∀ i, (b : WithBot ℝ) ≤ p.val L (t i)) →
    ((b + Flat.width cs * Real.log (Fintype.card I) : ℝ) : WithBot ℝ) ≤ p.val L (∑ i, t i)

end AbcDConjecture.ABC.Cost
