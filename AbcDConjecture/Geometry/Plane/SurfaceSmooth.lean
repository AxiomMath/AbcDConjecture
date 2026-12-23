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
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Geometry.Plane.Smooth.Chart
import AbcDConjecture.Geometry.Plane.Smooth.ChartDimension
import AbcDConjecture.Geometry.Plane.Smooth.Dimension
import AbcDConjecture.Geometry.Plane.Smooth.Integral
import AbcDConjecture.Geometry.Plane.Smooth.Projective
import AbcDConjecture.Geometry.Plane.SurfaceCharts
import Mathlib.Algebra.Algebra.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.RingTheory.RingHom.Smooth

/-! # Geometric properties of smooth diagonal hypersurfaces -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.Plane

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem signedSurface_projective {K : Type} [Field K] (n : ℕ) (a : Fin 4 → Kˣ)
    (h : Vojta.Projective (projectiveSpaceToSpec K)) :
    Vojta.Projective (signedSurfaceToSpec n a) := by
  obtain ⟨ι, hι, g, hg⟩ := h
  refine ⟨ι, hι, signedSurfaceι n a ≫ g, ?_⟩
  have he : prod.lift (signedSurfaceToSpec n a) (signedSurfaceι n a ≫ g) =
      signedSurfaceι n a ≫ prod.lift (projectiveSpaceToSpec K) g := by
    apply prod.hom_ext <;> simp [signedSurfaceToSpec]
  rw [he]
  exact IsClosedImmersion.comp _ _

/-- Smoothness, projectivity, dimension and geometric integrality of the signed
hypersurface in projective three-space. -/
theorem surface_smooth {K : Type} [Field K] [CharZero K]
    (n : ℕ) (hn : 0 < n) (a : Fin 4 → Kˣ) :
    let π := signedSurfaceToSpec n a
    Smooth π ∧ Vojta.Projective π ∧ GeometricallyIntegral π ∧
      topologicalKrullDim (signedSurface n a) = 2 := by
  obtain ⟨charts, hchart, hbase⟩ := surface_charts n hn a
  dsimp only
  refine ⟨?_, signedSurface_projective n a (projectiveSpace_projective K), ?_,
    signedSurface_dimension_of_charts charts (surfaceChartRing_dimension n hn a)⟩
  · let U := signedSurfaceChartCover charts
    have : IsZariskiLocalAtSource (@Smooth : MorphismProperty Scheme.{0}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
    refine IsZariskiLocalAtSource.of_openCover (P := @Smooth)
      (f := signedSurfaceToSpec n a) U (fun i ↦ ?_)
    change Smooth ((charts i).ι ≫ signedSurfaceToSpec n a)
    rw [hchart i]
    exact surface_chart_smooth n a i hn
  · rw [geometricallyIntegral_iff, geometrically_iff_of_commRing]
    intro L _ _ Y f g hY
    let : CharZero L := Algebra.charZero_of_charZero K L
    let b := fun i ↦ Units.map (algebraMap K L).toMonoidHom (a i)
    obtain ⟨q, hq, _, _⟩ := (hbase L).1
    have : IsIntegral (signedSurface n b) := signedSurface_isIntegral n hn b
    exact IsIntegral.of_isIso (hq.isoPullback ≪≫ hY.isoPullback.symm).hom

end AbcDConjecture.Plane
