/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Cost.Data
public import AbcDConjecture.ABC.Cost.MarkedTensor
public import AbcDConjecture.ABC.Cost.Scene
public import AbcDConjecture.ABC.Cost.Stack
public import AbcDConjecture.ABC.HeightPrice.Spec
public import AbcDConjecture.ABC.Probes
public import AbcDConjecture.ABC.Scale
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Abstract
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Defs
public import AbcDConjecture.Transcendence.Tensor.Flat.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Price bound for a distinguished position

Given characteristic-zero transport data, a placewise price bound, and a bound on the target's
price increment, the first probe at the target can be inserted as the distinguished position among
copies of the preceding stack at fixed price overhead. No monotonicity hypothesis on the stack
prices is required.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.ABC.Cost

open AbcDConjecture.Transcendence.Tensor AbcDConjecture.ExtendedRiemannHypothesis
open Real (log)

/-- Overhead in marked tensor prices (unit from bounded price increment, remainder
from the price-with-placewise-choice rule). -/
def markingCost (σ : Scale) : ℝ :=
  1 + (Flat.width σ.scene.sites + 1) * 300 / σ.zeta

/-- Bound for the dimension-independent contribution to log(stack size). -/
def intercept (σ : Scale) : ℝ :=
  σ.n * σ.B + log σ.N + log σ.S + σ.n * (σ.cmask * σ.B)

/-- Tallness threshold for applying price-with-placewise-choice to marked tensors. -/
def threshold (σ : Scale) : ℝ :=
  (16 + 8 * (log σ.mstar + σ.mstar * (intercept σ + 2 * σ.n))) / σ.zeta

/-- A single distinguished probe. If adjoining the target would not increase
price by much, we can insert its first probe at controlled cost. -/
def MarkedBound : Prop :=
  ∀ {σ : Scale} {K : Type} [Field K] [NumberField K]
    (d : Data K σ) (H : ColdPrice K) (i : Fin σ.N),
    d.Tall (threshold σ) → HeightPrice.Menu H → d.Wins i →
    H.real d.layout (algebraMap _ K ∘ d.U (i.val + 1)) ≤
      H.real d.layout (algebraMap _ K ∘ d.U i.val) + 1 / σ.mstar →
    ∀ m : ℕ, 1 ≤ m → m ≤ σ.mstar →
      H.val (wave d.layout σ.scene.M m)
          (markedTensor m (algebraMap _ K ∘ d.U i.val) (algebraMap _ K ∘ d.C i)) ≤
        ↑((m : ℝ) * H.real d.layout (algebraMap _ K ∘ d.U i.val) + markingCost σ)

end AbcDConjecture.ABC.Cost
