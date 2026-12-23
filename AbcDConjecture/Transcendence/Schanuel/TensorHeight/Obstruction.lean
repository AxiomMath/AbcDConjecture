/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.PeriodRelations.Score.Sectors
public import AbcDConjecture.Transcendence.Schanuel.ThermalPrice.Height
public import AbcDConjecture.Transcendence.Tensor.Flat.Profile
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Tensor height obstruction

The obstruction asks for a tight conic profile satisfying the thermal height condition
for each number field containing the imaginary unit.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.Transcendence.Schanuel.TensorHeight

open Tensor.Flat

/-- A tight conic profile with the height obstruction. -/
def HeightObstruction : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
    ∃ v : Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧ ThermalPrice.Height K v

end AbcDConjecture.Transcendence.Schanuel.TensorHeight
