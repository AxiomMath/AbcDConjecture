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
public import AbcDConjecture.Remarks.Fermat.Threshold.CurveDegree
import AbcDConjecture.Geometry.Plane.Places.FieldOne
import AbcDConjecture.Geometry.Plane.SurfaceSmooth
import AbcDConjecture.Remarks.Fermat.Curves.LineGenus
import AbcDConjecture.Remarks.Fermat.Threshold.CoordinateEvaluation
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Vojta.Comparison.Projective

/-! # Degree of the hyperplane line in a generating affine chart of a closed curve -/

open AlgebraicGeometry CategoryTheory MvPolynomial
open AbcDConjecture.Plane
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Remarks.Fermat

/-- Evaluating the chart at the generic point of a closed curve, with one coordinate normalized
to one, computes the hyperplane degree of *any* resolution. Generation of the curve function
field by the coordinates makes the computed degree strictly positive. -/
public theorem degree_of_generic_chart {K : Type}
    [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} (hn : 0 < n) {a : Fin 4 → Kˣ} {Y V : Scheme.{0}} [IsIntegral Y]
    (i : Y ⟶ signedSurface n a) [IsClosedImmersion i] (hd : topologicalKrullDim Y = 1)
    (f : V ⟶ Y) (hf : Vojta.Resolution (i ≫ signedSurfaceToSpec n a) ∅ f)
    (j : Fin 4) (x : Fin 4 → Y.functionField) (hx : x j = 1) :
    letI := LogDet.fieldScalars (i ≫ signedSurfaceToSpec n a)
    IntermediateField.adjoin K (Set.range x) = ⊤ →
    ∀ ev : SurfaceChartRing n a j →ₐ[K] Y.functionField,
      (∀ r : {r : Fin 4 // r ≠ j}, ev (Ideal.Quotient.mk _ (X r)) = x r) →
      Y.fromSpecStalk (genericPoint Y) ≫ i =
        Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ (canonicalChart n a j).ι →
      let h := Vojta.degree ((Scheme.Modules.pullback (f ≫ i)).obj (hyperplane n a))
      h = deg (lineDiv K x) ∧ 0 < h := by
  let π := signedSurfaceToSpec n a
  let ρ := i ≫ π
  let : Algebra K Y.functionField := LogDet.fieldScalars ρ
  intro hgen ev hev hpt
  have : AbcDConjecture.AlgebraicGeometry.IsProjective π :=
    (Vojta.Comparison.projective_iff _).mp (surface_smooth n hn a).2.1
  have hp := AbcDConjecture.AlgebraicGeometry.IsProjective.comp_isClosedImmersion (f := i) (g := π)
  have : IsCurve K (Y.functionField : Type) := isCurve_of_projective_dim_one ρ hp.embedding hd
  have : IsIntegral V := hf.1
  obtain ⟨hchart, hcoords⟩ := curveCoordinates_of_chart_evaluation i j x hx ev hev hpt
  rw [degree_resolution_hyperplane_eq j n a i ρ f hf hp.embedding hd hchart, hcoords]
  exact ⟨rfl, degree_lineDiv_pos_of_normalized hx hgen⟩

end AbcDConjecture.Remarks.Fermat
