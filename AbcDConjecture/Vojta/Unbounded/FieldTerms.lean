/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# Discriminant and ramification terms for the height estimates
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain

namespace AbcDConjecture.Vojta.Unbounded

/-- The base-field cost `Bᵤ(F)`, using the logarithm of the absolute root discriminant. -/
def cost (u : ℝ) (F : Type*) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + Real.log (rootDiscr F))

/-- The base-field cost in terms of the absolute discriminant and the degree over `ℚ`. -/
lemma cost_eq_discr (u : ℝ) (F : Type*) [Field F] [NumberField F] :
    cost u F =
      (Module.finrank ℚ F : ℝ) ^ u * (1 + Real.log |(discr F : ℝ)| / Module.finrank ℚ F) := by
  have h : 0 < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  rw [cost, rootDiscr_def, Int.cast_abs, Real.log_rpow h, inv_mul_eq_div]

/-- Relative ramification cost: sum `(e - 1) log Norm` in `E`, normalized by `[E : ℚ]`. -/
def charge (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

end AbcDConjecture.Vojta.Unbounded
