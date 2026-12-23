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
public import AbcDConjecture.Remarks.Fermat.Curves.Genus
public import AbcDConjecture.Remarks.Fermat.PlaneMap.Embedded
public import AbcDConjecture.Remarks.Fermat.Threshold.Hyperplane
import AbcDConjecture.Geometry.Plane.SurfaceSmooth
import AbcDConjecture.Remarks.Fermat.CanonicalCurveDegree.Resolution
import AbcDConjecture.Remarks.Fermat.PlaneMap.Diagonal
import AbcDConjecture.Remarks.Fermat.PlaneMap.Resolution
import AbcDConjecture.Remarks.Fermat.Threshold.SignedDegree
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionComparison
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # Finite projection from the normalization onto the diagonal plane curve -/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry (IsProjective)
open AbcDConjecture.Plane
open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Vojta
open AbcDConjecture.Vojta.Geometry (mapFn)
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Remarks.Fermat

/-- If a coordinate vanishes or three powers satisfy a diagonal relation, dropping the omitted
coordinate on any smooth projective model gives a finite surjection onto the smooth plane curve.
The extension degree of this very morphism times `n` is the hyperplane degree of the model. -/
public theorem finite_projection_of_three_term_relation
    {n : ℕ} {a : Fin 4 → qbarˣ} (hn : 3 ≤ n) (C : Curve (signedSurface n a)) (l : Fin 4) :
    let π := signedSurfaceToSpec n a
    letI := C.integral
    letI := C.closed
    HasPlaneRelation C l →
      (∃ (V : Scheme.{0}) (f : V ⟶ C.C), Resolution (C.i ≫ π) ∅ f) ∧
      ∀ {V : Scheme.{0}} (f : V ⟶ C.C) (hf : Resolution (C.i ≫ π) ∅ f),
        letI := hf.1
        let h := degree ((Scheme.Modules.pullback (f ≫ C.i)).obj (hyperplane n a))
        ∃ (b : Fin 3 → qbarˣ) (p : V ⟶ diagonalCurve n b),
          p ≫ diagonalCurveι n b = f ≫ C.i ≫ coordinateProjection n a l (by omega) ∧
          Smooth (diagonalCurveToSpec n b) ∧ Projective (diagonalCurveToSpec n b) ∧
          topologicalKrullDim (diagonalCurve n b) = 1 ∧ (diagonalPolynomial n b).totalDegree = n ∧
          IsFinite p ∧ ∃ (hs : Surjective p) (hD : IsIntegral (diagonalCurve n b)),
            letI := hs
            letI := hD
            letI := (mapFn p).hom.toAlgebra
            (n : ℤ) * (Module.finrank (diagonalCurve n b).functionField V.functionField : ℤ) = h ∧
              0 < h ∧ degree (logK (C.i ≫ π) ∅ f) = 2 * (curveGenus π C : ℤ) - 2 ∧
              ((n : ℤ) - 3) * h ≤ 2 * (curveGenus π C : ℤ) - 2 := by
  intro π
  let := C.integral
  let := C.closed
  let := LogDet.fieldScalars (C.i ≫ π)
  intro hplane
  have hn₀ : 0 < n := by omega
  have : IsProjective π := (Comparison.projective_iff π).mp (surface_smooth n hn₀ a).2.1
  have hC := IsProjective.comp_isClosedImmersion (f := C.i) (g := π)
  constructor
  · obtain ⟨V, f, hf, _⟩ := Comparison.exists_resolution_projective (π := C.i ≫ π) isClosed_empty
      Set.empty_ne_univ
    exact ⟨V, f, hf⟩
  obtain ⟨b, p, hfac, hfinite, hp, hdeg, hg⟩ := exists_finite_diagonal_projection hn C l
    ((hasPlaneRelation_iff C l).mp hplane)
  intro V f hf
  let := hf.1
  obtain ⟨hfin, hsur⟩ := finite_surjective_resolution (C.i ≫ π) hC.embedding C.dim f hf
  let := hf.2.2.2.1.isDominant
  obtain ⟨hsm, hD, hpr, hdim, hpoly⟩ := diagonalCurve_properties n hn₀ b
  have he := degree_resolution_eq_signedCurveDegree hn₀ C f hf
  have hh := signedCurveDegree_pos hn₀ C
  refine ⟨b, f ≫ p, by rw [Category.assoc, hfac], hsm, hpr, hdim, hpoly,
    inferInstance, inferInstance, hD, ?_, he ▸ hh,
    degree_logK_fermat_curve_resolution n a C f hf, ?_⟩
  · rw [finrank_comp_birat f hf.2.2.2.1 p, he]
    exact hdeg
  · rw [he]
    exact hg

end AbcDConjecture.Remarks.Fermat
