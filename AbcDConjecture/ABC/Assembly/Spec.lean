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
public import AbcDConjecture.ABC.Obstruction
public import AbcDConjecture.ABC.Scale
public import AbcDConjecture.ABC.Seed
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Assembly of transport data from probe certificates

Probes with polynomial certificates admit transport data at any prescribed height relative to the
logarithms of the dimensions.
-/

@[expose] public section

namespace AbcDConjecture.ABC.Assembly

/-- Probes with polynomial certificates give transport data. -/
def Spec : Prop :=
  ∀ (σ : Scale) (seed : Seed σ) (K : Type) [Field K] [NumberField K],
    seed.GivesProbes K → ∀ h₀ : ℝ, ∃ d : Cost.Data K σ, (∀ i, d.Wins i) ∧ d.Tall h₀ ∧ d.Decodable

end AbcDConjecture.ABC.Assembly
