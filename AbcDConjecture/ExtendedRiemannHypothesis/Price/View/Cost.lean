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
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.View.Expansion

/-!
# Price of tensors presented by views
-/

@[expose] public noncomputable section

namespace AbcDConjecture.ExtendedRiemannHypothesis.Price

variable {S K X : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) [Finite X]

/-- Price of the corresponding tensor. -/
def cost (V : View S X) (T : X → K) : WithBot ℝ :=
  p.val V.layout (V.expand T)

/--
Price with the full central label and all coefficients one. The price is zero for an empty label
space. The view is centered before evaluating the price.
-/
def center [Zero S] (V : View S X) : ℝ :=
  (p.cost V.center 1).unbotD 0

end AbcDConjecture.ExtendedRiemannHypothesis.Price
