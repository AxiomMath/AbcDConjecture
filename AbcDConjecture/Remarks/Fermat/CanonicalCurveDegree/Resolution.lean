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
public import AbcDConjecture.Remarks.Fermat.Curves.Genus
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Geometry.Plane.Bigness.BirationalField
import AbcDConjecture.Geometry.Plane.Smooth.Projective
import AbcDConjecture.Remarks.Fermat.CanonicalCurveDegree.Line
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Vojta.Comparison.Projective
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Canonical degree on resolutions of closed curves -/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry (IsProjective)
open AbcDConjecture.Plane (signedSurface signedSurfaceι signedSurfaceToSpec projectiveSpaceToSpec)
open AbcDConjecture.Transcendence (qbar)

namespace AbcDConjecture.Remarks.Fermat

/-- The canonical degree on every empty-boundary resolution of a closed curve is determined by
its geometric genus. The original curve need not be smooth. -/
public theorem degree_logK_curve_resolution {X V : Scheme.{0}} (π : X ⟶ Spec (.of qbar))
    (hπ : Vojta.Projective π) (C : Vojta.Curve X) (f : V ⟶ C.C)
    (hf : Vojta.Resolution (C.i ≫ π) ∅ f) :
    Vojta.degree (Vojta.logK (C.i ≫ π) ∅ f) = 2 * (curveGenus π C : ℤ) - 2 := by
  let : IsIntegral C.C := C.integral
  let : IsClosedImmersion C.i := C.closed
  let : IsProjective π := (Vojta.Comparison.projective_iff π).mp hπ
  have hC : Vojta.Projective (C.i ≫ π) :=
    (IsProjective.comp_isClosedImmersion (f := C.i) (g := π)).embedding
  let : IsIntegral V := hf.1
  let : Smooth (f ≫ C.i ≫ π) := hf.2.1
  have hd := (Plane.resolution_krullDim_eq (C.i ≫ π) hC f hf).trans C.dim
  rw [curveGenus_eq_of_resolution π C f hf]
  simpa only [Vojta.logK, Set.preimage_empty, Category.id_comp] using
    degree_logK_empty (f ≫ C.i ≫ π) hf.2.2.1 hd

/-- The canonical degree formula for a resolution of a closed curve on a signed Fermat
hypersurface. -/
public theorem degree_logK_fermat_curve_resolution (n : ℕ) (a : Fin 4 → qbarˣ)
    (C : Vojta.Curve (signedSurface n a)) {V : Scheme.{0}} (f : V ⟶ C.C)
    (hf : Vojta.Resolution (C.i ≫ signedSurfaceToSpec n a) ∅ f) :
    Vojta.degree (Vojta.logK (C.i ≫ signedSurfaceToSpec n a) ∅ f) =
      2 * (curveGenus (signedSurfaceToSpec n a) C : ℤ) - 2 := by
  have : IsProjective (projectiveSpaceToSpec (qbar : Type)) :=
    (Vojta.Comparison.projective_iff _).mp (Plane.projectiveSpace_projective qbar)
  have hπ : Vojta.Projective (signedSurfaceToSpec n a) :=
    (IsProjective.comp_isClosedImmersion
      (f := signedSurfaceι n a) (g := projectiveSpaceToSpec qbar)).embedding
  exact degree_logK_curve_resolution (signedSurfaceToSpec n a) hπ C f hf

end AbcDConjecture.Remarks.Fermat
