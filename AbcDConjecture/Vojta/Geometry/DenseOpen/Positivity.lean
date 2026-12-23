/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle

/-!
# Uniform positivity on a dense open

A log-general-type pair admits a dense open on which uniform positivity holds, including on
resolutions of log-general-type members of the finite recursion defining the maximal open.
-/

@[expose] public section

open CategoryTheory _root_.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry (IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap)

namespace AbcDConjecture.Vojta.Geometry.DenseOpen

/-- One open and one exponent work for every positive-dimensional log pair meeting that open. -/
def DenseOpenStatement (k : Type) [Field k] : Prop :=
  ∀ {X : Scheme.{0}} (π : X ⟶ Spec (.of k)) [IsProjective π] [IsIntegral X]
    (D : Set X) (_ : SNC π D) (_ : Big (logCanonical π D)) (H : Line X),
  ∃ (U : Set X), IsOpen U ∧ U.Nonempty ∧
    ∃ n : ℕ, 0 < n ∧
      ∀ {Y : Scheme} (f : Y ⟶ X) [IsProjective (f ≫ π)] [IsIntegral Y] [Nontrivial Y]
        (_ : SNC (f ≫ π) (f ⁻¹' D)) (_ : Big (lineMap f H)) (_ : (f ⁻¹' U).Nonempty),
      QEff (logCanonical (f ≫ π) (f ⁻¹' D) ^ n / lineMap f H)

/-- Uniform positivity over all algebraically closed fields of characteristic zero. -/
def DenseOpenTheorem : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], DenseOpenStatement k

end AbcDConjecture.Vojta.Geometry.DenseOpen
