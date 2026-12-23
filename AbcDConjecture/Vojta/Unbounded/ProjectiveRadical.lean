/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.NumberTheory.Height.NumberField

/-! # Projective height and radical over a number field -/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Unbounded

open NumberField IsDedekindDomain

variable {ι E : Type*} [Field E] [NumberField E]

/-- Absolute logarithmic projective height: divide the logarithmic height over `E` by `[E : ℚ]`. -/
def tupleHeight (a : ι → E) : ℝ :=
  Height.logHeight a / Module.finrank ℚ E

/-- Logarithmic radical, counting once each prime at which the coordinates do not all have
identical valuations. Each prime contributes its log norm divided by `[E : ℚ]`. -/
def radical (a : ι → E) : ℝ := open Classical in
  ∑ᶠ v : HeightOneSpectrum (𝓞 E),
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j)
    then 0 else Real.log v.asIdeal.absNorm / Module.finrank ℚ E

end AbcDConjecture.Vojta.Unbounded
