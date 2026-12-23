/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.SA.Defs
public import Mathlib.Basic.Complex.Basic

/-! The two coordinates of complex numbers. -/

namespace AbcDConjecture.Transcendence.Geo

public instance : SACoord ℂ :=
  ⟨fun f => f = Complex.re ∨ f = Complex.im⟩

end AbcDConjecture.Transcendence.Geo
