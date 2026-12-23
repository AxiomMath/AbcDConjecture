/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.WithBot

/-!
# Soft maximum on the real line with bottom

`logBot` sends zero to `⊥`, while `expBot` sends `⊥` to zero. `scaleBot`
scales finite entries and preserves `⊥` even when the factor is zero.
These operations define the finite log-sum-exp `soft`, with the ordinary
finite supremum as its zero-width case.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.ExtendedRiemannHypothesis

open Classical in
/-- The natural logarithm, with zero sent to `⊥`. -/
def logBot (x : ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x

/-- The exponential, with `⊥` sent to zero. -/
def expBot (x : WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp x

/-- Scale finite entries by `a`, preserving `⊥` for every `a`. -/
def scaleBot (a : ℝ) (x : WithBot ℝ) : WithBot ℝ := x.map (a * ·)

open Classical in
/-- The soft maximum at width `w`: the finite supremum at zero width, and
scaled log-sum-exp otherwise. -/
def soft {I : Type*} [Fintype I] (w : ℝ) (c : I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then Finset.univ.sup c else
    scaleBot w (logBot (∑ i, expBot (scaleBot w⁻¹ (c i))))

end AbcDConjecture.ExtendedRiemannHypothesis
