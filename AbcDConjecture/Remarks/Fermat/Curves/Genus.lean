/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.LogDet.SchemeData
import AbcDConjecture.Geometry.Plane.Bigness.BirationalField
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Equivalence
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Statements
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.AlgebraicGeometry.FunctionField

/-! # The geometric genus of an integral closed curve -/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Vojta.Unbounded.Four (genus)

namespace AbcDConjecture.Remarks.Fermat

/-- The geometric genus of an integral closed curve over `qbar`, computed from its function
field (and hence unchanged by normalization). -/
@[expose] public noncomputable def curveGenus {X : Scheme.{0}} (π : X ⟶ Spec (.of qbar))
    (C : Vojta.Curve X) : ℕ :=
  letI := C.integral
  letI := LogDet.fieldScalars (C.i ≫ π)
  genus qbar C.C.functionField

/-- The genus attached to the closed curve is the genus of each smooth projective
resolution, including when the embedded curve is singular. -/
public theorem curveGenus_eq_of_resolution {X V : Scheme.{0}} (π : X ⟶ Spec (.of qbar))
    (C : Vojta.Curve X) (f : V ⟶ C.C) (hf : Vojta.Resolution (C.i ≫ π) ∅ f) :
    letI := hf.1
    letI := LogDet.fieldScalars (f ≫ C.i ≫ π)
    curveGenus π C = genus qbar V.functionField := by
  let _ := C.integral
  let _ := hf.1
  let _ := LogDet.fieldScalars (C.i ≫ π)
  let _ := LogDet.fieldScalars (f ≫ C.i ≫ π)
  obtain ⟨e⟩ := Plane.resolution_functionField_equiv (C.i ≫ π) f hf
  exact Vojta.Unbounded.Four.genus_eq_of_equiv e

end AbcDConjecture.Remarks.Fermat
