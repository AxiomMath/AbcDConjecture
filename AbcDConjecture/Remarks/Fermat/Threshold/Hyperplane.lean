/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Surface
public import AbcDConjecture.Geometry.Threshold.ReferencePresentation
public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
import AbcDConjecture.Geometry.Threshold.ReferenceCharts
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Representation
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # The hyperplane bundle of a signed Fermat surface -/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap rawMap isUnit_rawMap)
open AbcDConjecture.Vojta.Comparison

namespace AbcDConjecture.Remarks.Fermat

variable {K : Type} [Field K] (n : ℕ) (a : Fin 4 → Kˣ)

/-- The restriction of the tautological quotient line of projective three-space. -/
@[expose]
public noncomputable def hyperplane : (Plane.signedSurface n a).Modules :=
  Vojta.Geometry.Bridge.sheaf (lineMap (Plane.signedSurfaceι n a) (Threshold.referenceO1 K 4))

end AbcDConjecture.Remarks.Fermat
