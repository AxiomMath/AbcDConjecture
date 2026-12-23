/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Vojta.Statements
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Geometry.Numerical.ChernClasses
import AbcDConjecture.Vojta.Geometry.Numerical.CurveFacts
import AbcDConjecture.Vojta.Geometry.Numerical.CurveImage

/-!
# Numerical facts for projective varieties

Curve degree is computed by eventual differences of section dimensions. The space of curve
tests is controlled by the Chern classes of invertible sheaves; no smoothness or choice of
embedding is required of the ambient variety.
-/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta.Geometry

open AbcDConjecture.AlgebraicGeometry (IsProjective)

/-- The numerical properties of the native sheaf classes over an algebraically closed field
of characteristic zero. -/
public theorem numericalFacts {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (.of k)) [IsProjective π] :
    Vojta.NumericalFacts X where
  curve := Numerical.curveFacts π
  curves := curves
  num := Numerical.num π
  iso _ _ _ e := Comparison.numClass_iso e
  finite_dim := NumericalDimension.finite_numericalSpace π

end AbcDConjecture.Vojta.Geometry
