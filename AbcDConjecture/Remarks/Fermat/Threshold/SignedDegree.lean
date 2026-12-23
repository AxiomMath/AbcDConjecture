/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Remarks.Fermat.Curves.GeometricProjection
public import AbcDConjecture.Remarks.Fermat.Threshold.Hyperplane
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Remarks.Fermat.Curves.Generic
import AbcDConjecture.Remarks.Fermat.Threshold.GenericDegree

/-! # The degree of a closed Fermat curve on any resolution -/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.Plane
open AbcDConjecture.Transcendence (qbar)

namespace AbcDConjecture.Remarks.Fermat

/-- The numerical degree of the hyperplane restricted to a resolution is the coordinate
degree of the curve used to measure the degree of its plane projection. -/
public theorem degree_resolution_eq_signedCurveDegree {n : ℕ} (hn : 0 < n) {a : Fin 4 → qbarˣ}
    (C : Vojta.Curve (signedSurface n a)) {V : Scheme.{0}} (f : V ⟶ C.C)
    (hf : Vojta.Resolution (C.i ≫ signedSurfaceToSpec n a) ∅ f) :
    Vojta.degree ((Scheme.Modules.pullback (f ≫ C.i)).obj (hyperplane n a)) =
      signedCurveDegree C := by
  let _ := C.integral
  let _ := C.closed
  obtain ⟨j, hj, hgen, _, _, ev, he, hfac⟩ := genericSurfaceCoordinates_spec C.i
  exact (degree_of_generic_chart hn C.i C.dim f hf j _ hj hgen ev he hfac).1

end AbcDConjecture.Remarks.Fermat
