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
public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The closed diagonal hypersurface in projective two-space -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped BigOperators

namespace AbcDConjecture.Remarks.Fermat

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "planeGrading" => homogeneousSubmodule (Fin 3)

variable {K : Type u} [Field K] (k : ℕ) (a : Fin 3 → Kˣ)

/-- A diagonal homogeneous equation with three nonzero coefficients. -/
@[expose] def diagonalPolynomial : MvPolynomial (Fin 3) K :=
  ∑ i, C (a i : K) * X i ^ k

/-- Each summand has total degree `k`. -/
theorem diagonalPolynomial_isHomogeneous : (diagonalPolynomial k a).IsHomogeneous k := by
  change diagonalPolynomial k a ∈ planeGrading K k
  apply Submodule.sum_mem
  intro i _
  exact isHomogeneous_C_mul_X_pow _ _ _

/-- The principal homogeneous ideal, without taking its radical. -/
@[expose] def diagonalIdeal : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {diagonalPolynomial k a}

/-- The equation generates a homogeneous ideal. -/
theorem diagonalIdeal_isHomogeneous : (diagonalIdeal k a).IsHomogeneous (planeGrading K) := by
  apply Ideal.homogeneous_span
  rintro _ (rfl : _ = _)
  exact ⟨k, diagonalPolynomial_isHomogeneous k a⟩

/-- The homogeneous coordinate ring of the diagonal hypersurface. -/
abbrev diagonalRing := MvPolynomial (Fin 3) K ⧸ diagonalIdeal k a

/-- The inherited grading on the homogeneous coordinate ring. -/
@[expose] def diagonalGrading (d : ℕ) : AddSubgroup (diagonalRing k a) :=
  Plane.SurfaceAux.quotientGrade (planeGrading K) (diagonalIdeal k a) d

instance diagonalGradedRing : GradedRing (diagonalGrading k a) :=
  Plane.SurfaceAux.quotientGradedRing (planeGrading K) (diagonalIdeal k a)
    (diagonalIdeal_isHomogeneous k a)

/-- The graded quotient by the equation. -/
@[expose] def diagonalQuotient : planeGrading K →+*ᵍ diagonalGrading k a where
  toRingHom := Ideal.Quotient.mk (diagonalIdeal k a)
  map_mem := fun hx ↦ ⟨_, hx, rfl⟩

private theorem diagonalQuotient_lifts (d : ℕ) (y : diagonalRing k a)
    (hy : y ∈ diagonalGrading k a d) : ∃ x ∈ planeGrading K d, diagonalQuotient k a x = y := hy

/-- The quotient sends the irrelevant ideal onto an ideal containing all positive degrees. -/
theorem diagonal_irrelevant_le_map :
    HomogeneousIdeal.irrelevant (diagonalGrading k a) ≤
      (HomogeneousIdeal.irrelevant (planeGrading K)).map (diagonalQuotient k a) :=
  Plane.irrelevant_le_map_of_lifts _ (diagonalQuotient_lifts k a)

/-- The scheme-theoretic diagonal hypersurface of the projective plane. -/
@[expose]
def diagonalCurve : Scheme.{u} := Proj (diagonalGrading k a)

/-- The inclusion of the diagonal hypersurface into the projective plane. -/
@[expose] def diagonalCurveι : diagonalCurve k a ⟶ Proj (planeGrading K) :=
  Proj.map (diagonalQuotient k a) (diagonal_irrelevant_le_map k a)

instance diagonalCurveι_isClosedImmersion : IsClosedImmersion (diagonalCurveι k a) :=
  Plane.projMap_isClosedImmersion_of_lifts _ (diagonalQuotient_lifts k a)
    (diagonal_irrelevant_le_map k a)

/-- The structure morphism of the closed diagonal hypersurface. -/
@[expose] def diagonalCurveToSpec {K : Type} [Field K] (k : ℕ) (a : Fin 3 → Kˣ) :
    diagonalCurve k a ⟶ Spec (.of K) :=
  diagonalCurveι k a ≫ Threshold.projection K 3

/-- The vanishing locus of the diagonal equation in the ambient plane. -/
abbrev diagonalZeroLocus : Set (Proj (planeGrading K)) :=
  ProjectiveSpectrum.zeroLocus (planeGrading K) {diagonalPolynomial k a}

/-- The image of the closed immersion is the zero locus of its homogeneous equation. -/
theorem range_diagonalCurveι : Set.range (diagonalCurveι k a) = diagonalZeroLocus k a := by
  let q := diagonalQuotient k a
  have hq : Function.Surjective q.toRingHom := Ideal.Quotient.mk_surjective
  have hk : RingHom.ker q.toRingHom = diagonalIdeal k a := Ideal.mk_ker
  have hzero : q (diagonalPolynomial k a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  ext p
  let t : ProjectiveSpectrum (planeGrading K) := p
  have ht : t ∈ ProjectiveSpectrum.zeroLocus (planeGrading K) {diagonalPolynomial k a} ↔
      diagonalPolynomial k a ∈ t.asHomogeneousIdeal :=
    (ProjectiveSpectrum.mem_zeroLocus _ _ _).trans Set.singleton_subset_iff
  change (∃ y : ProjectiveSpectrum (diagonalGrading k a),
    ProjectiveSpectrum.comapFun q (diagonal_irrelevant_le_map k a) y = t) ↔
    t ∈ ProjectiveSpectrum.zeroLocus (planeGrading K) {diagonalPolynomial k a}
  rw [ht]
  constructor
  · rintro ⟨y, rfl⟩
    change q (diagonalPolynomial k a) ∈ y.asHomogeneousIdeal
    rw [hzero]
    exact y.asHomogeneousIdeal.toIdeal.zero_mem
  · intro hp
    let J := t.asHomogeneousIdeal.map q
    have hker : RingHom.ker q.toRingHom ≤ t.asHomogeneousIdeal.toIdeal := by
      rw [hk, diagonalIdeal, Ideal.span_le]
      exact Set.singleton_subset_iff.mpr hp
    have hcomp : J.comap q = t.asHomogeneousIdeal := by
      apply HomogeneousIdeal.ext
      change (t.asHomogeneousIdeal.toIdeal.map q.toRingHom).comap q.toRingHom = _
      rw [Ideal.comap_map_of_surjective' _ hq, sup_eq_left.mpr hker]
    let := t.isPrime
    have hJ : J.toIdeal.IsPrime := Ideal.map_isPrime_of_surjective hq hker
    have hirr : ¬ HomogeneousIdeal.irrelevant (diagonalGrading k a) ≤ J := by
      intro h
      apply t.not_irrelevant_le
      rw [← hcomp]
      change (HomogeneousIdeal.irrelevant (planeGrading K)).toIdeal ≤ _
      rw [HomogeneousIdeal.toIdeal_irrelevant_le]
      intro d hd z hz
      exact h (HomogeneousIdeal.mem_irrelevant_of_mem _ hd (q.map_mem hz))
    exact ⟨⟨J, hJ, hirr⟩, ProjectiveSpectrum.ext hcomp⟩

end AbcDConjecture.Remarks.Fermat
