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
public import AbcDConjecture.Geometry.Plane.ChartDefs
public import AbcDConjecture.Geometry.Plane.SurfaceCharts
public import AbcDConjecture.Vojta.Statements
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import AbcDConjecture.Geometry.Plane.ChartPoints
import AbcDConjecture.Geometry.Plane.GenericSubvariety
import AbcDConjecture.Geometry.Plane.Places.FieldOne
import AbcDConjecture.Geometry.Plane.SurfaceSmooth
import AbcDConjecture.Geometry.Plane.SignedPowerRelations
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! # Generic coordinates of closed subvarieties of signed Fermat surfaces -/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open scoped BigOperators

namespace AbcDConjecture.Plane

/-- Coordinates of the generic point in a standard affine chart generate the subvariety's
function field. Testing a homogeneous equation on this tuple tests it on the *entire*
closed subvariety, not merely on an abstract solution of the Fermat equation. The chart
coordinate is normalized to one, including when other coordinates vanish identically. -/
theorem exists_generic_coordinates {K : Type} [Field K] {Y : Scheme.{0}} [IsIntegral Y]
    {n : ℕ} {a : Fin 4 → Kˣ} (i : Y ⟶ signedSurface n a) [IsClosedImmersion i] :
    letI := LogDet.fieldScalars (i ≫ signedSurfaceToSpec n a)
    ∃ (x : Fin 4 → Y.functionField) (j : Fin 4), x j = 1 ∧
      IntermediateField.adjoin K (Set.range x) = ⊤ ∧
      (∑ t, algebraMap K Y.functionField (a t : K) * x t ^ n) = 0 ∧
      (∀ (f : MvPolynomial (Fin 4) K) (d : ℕ), f.IsHomogeneous d →
        (Set.range i ⊆ surfaceZeroLocus n a f ↔ aeval x f = 0)) ∧
      ∃ h : SurfaceChartRing n a j →ₐ[K] Y.functionField,
        (∀ r, h (Ideal.Quotient.mk _ (X r)) = x r) ∧
        Y.fromSpecStalk (genericPoint Y) ≫ i =
          Spec.map (CommRingCat.ofHom h.toRingHom) ≫ (canonicalChart n a j).ι := by
  classical
  let φ := i ≫ signedSurfaceToSpec n a
  let F := Y.functionField
  let : Algebra K F := LogDet.fieldScalars φ
  let P : Vojta.Pt (signedSurfaceToSpec n a) (F : Type) :=
    ⟨Y.fromSpecStalk (genericPoint Y) ≫ i, by rw [Category.assoc]; exact generic_to_base φ⟩
  obtain ⟨E, heval⟩ := surface_charts_points (L := (F : Type)) (canonicalChart n a)
    (canonicalChart_toSpec n a)
  obtain ⟨v, hv, hvP, hs⟩ := (E P).property
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let x := fun t ↦ v t / v j
  have hxj : x j = 1 := div_self hj
  have hx : x ≠ 0 := fun h ↦ one_ne_zero (hxj.symm.trans (congrFun h j))
  have hxP : Projectivization.mk F x hx = (E P).val := by
    refine Eq.trans ((Projectivization.mk_eq_mk_iff' F x v hx hv).mpr ⟨(v j)⁻¹, ?_⟩) hvP
    ext t
    exact (div_eq_inv_mul _ _).symm
  obtain ⟨h, hc, hf⟩ := (heval P v hv hvP).2 j hj
  refine ⟨x, j, hxj, generic_ratios_generate i (canonicalChart n a j) h hf v hc, ?_, ?_,
    h, hc, hf⟩
  · change (∑ t, algebraMap K F (a t : K) * (v t / v j) ^ n) = 0
    simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div, hs, zero_div]
  · intro f d hd
    rw [← (heval P x hx hxP).1 f d hd]
    constructor
    · rintro h _ ⟨z, rfl⟩
      exact h ⟨Y.fromSpecStalk (genericPoint Y) z, rfl⟩
    · intro h
      have hη := h (Set.mem_range_self (IsLocalRing.closedPoint F))
      change i (Y.fromSpecStalk (genericPoint Y) (IsLocalRing.closedPoint _)) ∈ _ at hη
      rw [Scheme.fromSpecStalk_closedPoint] at hη
      rintro _ ⟨y, rfl⟩
      exact ((genericPoint_spec Y).specializes (Set.mem_univ y)).mem_closed
        ((isClosed_surfaceZeroLocus f).preimage i.continuous) hη

end AbcDConjecture.Plane

namespace AbcDConjecture.Remarks.Fermat

open Plane

variable {K : Type} [Field K] {Y : Scheme.{0}} [IsIntegral Y]
    {n : ℕ} {a : Fin 4 → Kˣ} (i : Y ⟶ signedSurface n a) [IsClosedImmersion i]

/-- A tuple of normalized chart coordinates of the generic point of a closed subvariety. -/
noncomputable def genericSurfaceCoordinates : Fin 4 → Y.functionField :=
  (exists_generic_coordinates i).choose

/-- The coordinate map of the affine chart furnishing `genericSurfaceCoordinates`.
Its generic-point factorization identifies the chosen tuple with the projective embedding. -/
theorem genericSurfaceCoordinates_spec :
    letI := LogDet.fieldScalars (i ≫ signedSurfaceToSpec n a)
    let x := genericSurfaceCoordinates i
    ∃ (j : Fin 4), x j = 1 ∧ IntermediateField.adjoin K (Set.range x) = ⊤ ∧
      (∑ t, algebraMap K Y.functionField (a t : K) * x t ^ n) = 0 ∧
      (∀ (f : MvPolynomial (Fin 4) K) (d : ℕ), f.IsHomogeneous d →
        (Set.range i ⊆ surfaceZeroLocus n a f ↔ aeval x f = 0)) ∧
      ∃ h : SurfaceChartRing n a j →ₐ[K] Y.functionField,
        (∀ r, h (Ideal.Quotient.mk _ (X r)) = x r) ∧
        Y.fromSpecStalk (genericPoint Y) ≫ i =
          Spec.map (CommRingCat.ofHom h.toRingHom) ≫ (canonicalChart n a j).ι :=
  (exists_generic_coordinates i).choose_spec

/-- The structural field of every integral closed curve on a signed surface is an algebraic
function field in one variable. -/
theorem isCurve_signedSurface [CharZero K] (hn : 0 < n) (C : Vojta.Curve (signedSurface n a)) :
    letI := C.integral
    letI := LogDet.fieldScalars (C.i ≫ signedSurfaceToSpec n a)
    Vojta.Unbounded.Four.IsCurve K (C.C.functionField : Type) := by
  let _ := C.integral
  let _ := C.closed
  let _ : AbcDConjecture.AlgebraicGeometry.IsProjective (signedSurfaceToSpec n a) :=
    ⟨(surface_smooth n hn a).2.1⟩
  exact isCurve_of_projective_dim_one _
    (AbcDConjecture.AlgebraicGeometry.IsProjective.comp_isClosedImmersion
      (f := C.i) (g := signedSurfaceToSpec n a)).embedding C.dim

/-- Some ratio of the generic coordinates is nonconstant on every closed curve. -/
theorem genericSurfaceCoordinates_nonconstant [CharZero K] (hn : 0 < n)
    (C : Vojta.Curve (signedSurface n a)) :
    letI := C.integral
    letI := C.closed
    letI := LogDet.fieldScalars (C.i ≫ signedSurfaceToSpec n a)
    let x := genericSurfaceCoordinates C.i
    ∃ r j, x j ≠ 0 ∧ Vojta.Unbounded.Four.Nonconstant K (x r / x j) := by
  let _ := C.integral
  let _ := C.closed
  let _ := LogDet.fieldScalars (C.i ≫ signedSurfaceToSpec n a)
  let _ := isCurve_signedSurface hn C
  obtain ⟨j, hj, hg, _⟩ := genericSurfaceCoordinates_spec C.i
  obtain ⟨r, hr⟩ := exists_nonconstant_of_adjoin_range hg
  exact ⟨r, j, hj ▸ one_ne_zero, by simpa only [hj, div_one] using hr⟩

end AbcDConjecture.Remarks.Fermat
