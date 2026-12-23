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
public import AbcDConjecture.Geometry.Plane.SurfaceCharts
import AbcDConjecture.Geometry.Plane.ChartPoints
import AbcDConjecture.Geometry.Plane.GenericSubvariety
import AbcDConjecture.Remarks.Fermat.Threshold.CoordinateEvaluation
import AbcDConjecture.Remarks.Fermat.Threshold.CurveDegree
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! # Changing the affine chart of a generic Fermat point -/

open AlgebraicGeometry CategoryTheory MvPolynomial
open AbcDConjecture.Plane
open AbcDConjecture.AlgebraicGeometry.Scheme (atGen)

namespace AbcDConjecture.Remarks.Fermat

/-- A generic chart presentation can be changed to any denominator whose coordinate in the
original presentation is nonzero. The new evaluation takes each affine generator to the ratio
in the original tuple, including when its numerator vanishes. -/
public theorem generic_chart_at_nonzero {K : Type} [Field K] {n : ℕ} {a : Fin 4 → Kˣ}
    {Y : Scheme.{0}} [IsIntegral Y] (i : Y ⟶ signedSurface n a)
    {b j : Fin 4} (x : Fin 4 → Y.functionField) (hb : x b = 1) (hj : x j ≠ 0) :
    letI := LogDet.fieldScalars (i ≫ signedSurfaceToSpec n a)
    ∀ ev : SurfaceChartRing n a b →ₐ[K] Y.functionField,
      (∀ r : {r : Fin 4 // r ≠ b}, ev (Ideal.Quotient.mk _ (X r)) = x r) →
      Y.fromSpecStalk (genericPoint Y) ≫ i =
        Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ (canonicalChart n a b).ι →
      ∃ h : SurfaceChartRing n a j →ₐ[K] Y.functionField,
        (∀ r : {r : Fin 4 // r ≠ j}, h (Ideal.Quotient.mk _ (X r)) = x r / x j) ∧
        Y.fromSpecStalk (genericPoint Y) ≫ i =
          Spec.map (CommRingCat.ofHom h.toRingHom) ≫ (canonicalChart n a j).ι := by
  let F := Y.functionField
  let := LogDet.fieldScalars (i ≫ signedSurfaceToSpec n a)
  intro ev hev hpt
  let P : Vojta.Pt (signedSurfaceToSpec n a) (F : Type) :=
    ⟨Y.fromSpecStalk (genericPoint Y) ≫ i, by rw [Category.assoc]; exact generic_to_base _⟩
  obtain ⟨E, heval⟩ := surface_charts_points (L := (F : Type)) (canonicalChart n a)
    (canonicalChart_toSpec n a)
  obtain ⟨v, hv, hvP, _⟩ := (E P).property
  obtain ⟨d, hd⟩ : ∃ d, v d ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨evalD, hcD, hD⟩ := (heval P v hv hvP).2 d hd
  let g := i ≫ signedSurfaceι n a
  let z := fun r ↦ atGen Y (coordRaw g r)
  obtain ⟨_, hzB⟩ := curveCoordinates_of_chart_evaluation i b x hb ev hev hpt
  obtain ⟨_, hzD⟩ := curveCoordinates_of_chart_evaluation i d (fun r ↦ v r / v d)
    (div_self hd) evalD hcD hD
  have hB (r) : z r / z b = x r := congrFun hzB r
  have hD' (r) : z r / z d = v r / v d := congrFun hzD r
  have hzb : z b ≠ 0 := fun h ↦ zero_ne_one (by simpa only [h, div_zero, hb] using hB b)
  have hzd : z d ≠ 0 := fun h ↦ zero_ne_one (by simpa only [h, div_zero, div_self hd] using hD' d)
  have hzj : z j ≠ 0 := fun h ↦ hj (by rw [← hB, h, zero_div])
  have hvj : v j ≠ 0 := fun h ↦ div_ne_zero hzj hzd (by rw [hD', h, zero_div])
  obtain ⟨h, hh, hfac⟩ := (heval P v hv hvP).2 j hvj
  refine ⟨h, fun r ↦ (hh r).trans ?_, hfac⟩
  rw [← div_div_div_cancel_right₀ hd (v r) (v j), ← hD', ← hD',
    div_div_div_cancel_right₀ hzd, ← hB, ← hB, div_div_div_cancel_right₀ hzb]

end AbcDConjecture.Remarks.Fermat
