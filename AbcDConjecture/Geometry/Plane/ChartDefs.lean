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
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Definitions for the standard charts on a signed surface -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped BigOperators

namespace AbcDConjecture.Plane

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The coordinate ring obtained by setting one of the four coordinates to one. -/
abbrev SurfaceChartRing {K : Type} [Field K] (n : ℕ) (a : Fin 4 → Kˣ) (i : Fin 4) :=
  MvPolynomial {j : Fin 4 // j ≠ i} K ⧸ Ideal.span
    {C (a i : K) + ∑ j : {j : Fin 4 // j ≠ i}, C (a j : K) * X j ^ n}

/-- Test a homogeneous equation on the image of a point of the signed subscheme. -/
@[expose] def surfaceZeroLocus {K : Type} [Field K] (n : ℕ) (a : Fin 4 → Kˣ)
    (f : MvPolynomial (Fin 4) K) : Set (signedSurface n a) :=
  signedSurfaceι n a ⁻¹' ProjectiveSpectrum.zeroLocus (projectiveGrading K) {f}

variable {K : Type} [Field K] {n : ℕ} {a : Fin 4 → Kˣ}

/-- The degree-one coordinate in the homogeneous quotient. -/
abbrev coordClass (n : ℕ) (a : Fin 4 → Kˣ) (i : Fin 4) := signedSurfaceQuotient n a (X i)

/-- The class of a coordinate still has degree one. -/
theorem coordClass_mem (i : Fin 4) : coordClass n a i ∈ signedSurfaceGrading n a 1 :=
  (signedSurfaceQuotient n a).map_mem (MvPolynomial.isHomogeneous_X K i)

/-- The affine generator on the `i`-chart is the fraction `X_j / X_i`. -/
def chartRatio (n : ℕ) (a : Fin 4 → Kˣ) (i j : Fin 4) :
    HomogeneousLocalization.Away (signedSurfaceGrading n a) (coordClass n a i) :=
  HomogeneousLocalization.Away.mk _ (coordClass_mem i) 1 (coordClass n a j)
    (by simpa using coordClass_mem (n := n) (a := a) j)

/-- The chosen coordinate ratio as a homogeneous fraction. -/
theorem chartRatio_eq_mk (n : ℕ) (a : Fin 4 → Kˣ) (i j : Fin 4) :
    chartRatio n a i j = HomogeneousLocalization.Away.mk _ (coordClass_mem i) 1 (coordClass n a j)
      (by simpa using coordClass_mem (n := n) (a := a) j) := by
  unfold chartRatio
  rfl

/-- Presentation of the canonical affine chart with the ratios as distinguished generators. -/
structure ChartPresentation (n : ℕ) (a : Fin 4 → Kˣ) (i : Fin 4) where
  /-- Dehomogenization of the degree-zero localization. -/
  equiv : HomogeneousLocalization.Away (signedSurfaceGrading n a) (coordClass n a i) ≃+*
    SurfaceChartRing n a i
  /-- Images of the fractions specifying the chart coordinates. -/
  ratio (j : {j : Fin 4 // j ≠ i}) : equiv (chartRatio n a i j) = Ideal.Quotient.mk _ (X j)

/-- Inclusion of the affine scheme in the projective hypersurface using its chart presentation. -/
@[expose] def ChartPresentation.ι {i : Fin 4} (C : ChartPresentation n a i) :
    Spec (.of (SurfaceChartRing n a i)) ⟶ signedSurface n a :=
  Spec.map (CommRingCat.ofHom C.equiv.toRingHom) ≫ Proj.awayι _ _ (coordClass_mem i) (by decide)

end

end AbcDConjecture.Plane
