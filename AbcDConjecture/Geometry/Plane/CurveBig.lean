/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Bigness.CanonicalPowers
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Statements
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.AlgebraicGeometry.FunctionField
import AbcDConjecture.Geometry.Plane.Bigness.BirationalField
import AbcDConjecture.Geometry.Plane.Bigness.PowerFrames
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionComparison
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorTheory
import AbcDConjecture.Geometry.Plane.Bigness.Dimension
import AbcDConjecture.Geometry.Plane.Places.Projective
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Equivalence

/-! # The deficiency genus and general type of an integral projective curve -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AbcDConjecture.Vojta.Unbounded.Four
open AbcDConjecture.Transcendence (qbar)

namespace AbcDConjecture.Plane

/-- Transport dimension and genus to a smooth projective resolution, then apply the canonical
power comparison on that resolution. -/
theorem curve_general_type_of_resolution {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [FunctionFieldTheory.{0, 0} k] {V Y : Scheme.{0}} [IsIntegral V] [IsIntegral Y]
    (π : V ⟶ Spec (.of k)) (hp : Vojta.Projective π) (hd : topologicalKrullDim V = 1)
    (f : Y ⟶ V) (hres : Vojta.Resolution π ∅ f)
    (hframes : HasCanonicalPowerFrames (f ≫ π) (Vojta.logK π ∅ f))
    (hg : letI : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
          letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤).hom.toAlgebra
          2 ≤ genus k (V.functionField : Type)) : Vojta.GeneralType π ∅ := by
  let : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
  let : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤).hom.toAlgebra
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ π).appTop ≫ Y.germToFunctionField ⊤).hom.toAlgebra
  obtain ⟨e⟩ := resolution_functionField_equiv π f hres
  have hgy : 2 ≤ genus k (Y.functionField : Type) := by rwa [← genus_eq_of_equiv e]
  let : IsProper π := isProper_of_vojta_projective hp
  let : Smooth (f ≫ π) := hres.2.1
  have hdy : topologicalKrullDim Y = 1 := by
    rw [curveModel_dim_eq_trdeg (f ≫ π), ← e.trdeg_eq, ← curveModel_dim_eq_trdeg π, hd]
  exact ⟨Y, f, hres, big_of_genus_ge_two (f ≫ π) hres.2.2.1 hdy _ hframes hgy⟩

/-- A projective curve whose function field has deficiency genus at least two is of
geometric general type with empty boundary. -/
theorem curve_general_type {V : Scheme.{0}} [IsIntegral V]
    (π : V ⟶ Spec (.of qbar)) (hp : Vojta.Projective π) (hd : topologicalKrullDim V = 1)
    (hg : letI : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
          letI := ((Scheme.ΓSpecIso (.of qbar)).inv ≫ π.appTop ≫
            V.germToFunctionField ⊤).hom.toAlgebra
          2 ≤ genus qbar (V.functionField : Type)) :
    Vojta.GeneralType π ∅ := by
  let : AbcDConjecture.AlgebraicGeometry.IsProjective π :=
    (Vojta.Comparison.projective_iff _).mp hp
  let : FunctionFieldTheory.{0, 0} qbar := functionFieldTheory qbar
  obtain ⟨Y, f, hf, _⟩ := Vojta.Comparison.exists_resolution_projective (π := π) isClosed_empty
    (Set.empty_ne_univ : (∅ : Set V) ≠ Set.univ)
  let : IsIntegral Y := hf.1
  let : Smooth (f ≫ π) := hf.2.1
  have hd' := (resolution_krullDim_eq π hp f hf).trans hd
  refine curve_general_type_of_resolution π hp hd f hf ?_ hg
  simpa only [Vojta.logK, Set.preimage_empty] using hasCanonicalPowerFrames_empty (f ≫ π) hd'

end AbcDConjecture.Plane
