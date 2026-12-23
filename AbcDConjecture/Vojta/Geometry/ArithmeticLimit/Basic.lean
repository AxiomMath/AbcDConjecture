/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.ArithmeticLimit.Core
public import AbcDConjecture.Vojta.Geometry.Slope.JacobianControl
public import Mathlib.NumberTheory.Height.NumberField

/-!
# The Jacobian criterion for the arithmetic limit
-/

@[expose] public section

open Filter

namespace AbcDConjecture.Vojta.Geometry

open ArithmeticLimit

variable {ι F : Type} [Field F]

/-- The Jacobian bound and primitive step condition on rational subfields of the limit. -/
def ArithmeticLimit.Jacobian {u : Ultrafilter ι} {h : ι → ℝ} {N : ι → Type} [∀ i, Field (N i)]
    [∀ i, NumberField (N i)] {φ : F →+* Ultrafield u N} (L : ArithmeticLimit u h N φ) : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (σ : K →+* F), RationalImage u φ σ →
    (restrict L.G σ).Steps L.τ ∧ (restrict L.G σ).LogJac ℚ L.τ

/-- The logarithmic Jacobian criterion for the globally valued arithmetic limit. -/
def ArithmeticLimitTheorem : Prop :=
  ∀ {ι F : Type} [Field F] [Countable F] (u : Ultrafilter ι) (h : ι → ℝ)
    (N : ι → Type) [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    (φ : F →+* Ultrafield u N),
    Tendsto h u atTop →
    (∀ x, ∃ C : ℝ, ∀ᶠ i in u, NumberField.absLogHeight₁ ((φ x).rep i) ≤ C * h i) →
    ∃ L : ArithmeticLimit u h N φ, L.Jacobian

end AbcDConjecture.Vojta.Geometry
