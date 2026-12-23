/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Hyperplane
public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Vojta.Statements
import all AbcDConjecture.Geometry.Coordinate
import all AbcDConjecture.Geometry.Hyperplane
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Geometry.Threshold.ProjBaseChange
import AbcDConjecture.Geometry.Threshold.ReferenceLine
import AbcDConjecture.Geometry.Threshold.ReferencePullback
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology

/-! # Charts, the reference line and the base change of the projective model -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem coord_homogeneous (R : Type*) [CommRing R] (n : ℕ) (j : Fin (n + 1)) :
    (zeroSumCoord R n j).IsHomogeneous 1 := by
  refine Fin.cases ?_ (fun i ↦ isHomogeneous_X R i) j
  exact (IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X R i).neg

private theorem map_coord {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (j : Fin (n + 1)) : map φ (zeroSumCoord R n j) = zeroSumCoord S n j := by
  refine Fin.cases ?_ (fun i ↦ MvPolynomial.map_X φ i) j
  simp [zeroSumCoord, map_sum]

private theorem model_loci_preimage {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (q : Proj (homogeneousSubmodule (Fin n) S) ⟶ Proj (homogeneousSubmodule (Fin n) R))
    (hq : ∀ d (f : MvPolynomial (Fin n) R), f.IsHomogeneous d →
      (q : (Proj (homogeneousSubmodule (Fin n) S)) → (Proj (homogeneousSubmodule (Fin n) R))) ⁻¹'
          (ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) R) {f} : Set (Proj _)) =
        ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) S) {map φ f}) :
    q ⁻¹' coordinateBoundary R n = coordinateBoundary S n ∧
      q ⁻¹' subsumLocus R n = subsumLocus S n := by
  constructor
  · have h := IsHomogeneous.prod Finset.univ (zeroSumCoord R n) (fun _ ↦ 1)
      (fun j _ ↦ coord_homogeneous R n j)
    simpa only [coordinateBoundary, map_prod, map_coord] using hq _ _ h
  · ext x
    have h (I : Finset (Fin (n + 1))) :
        q x ∈ (ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) R)
            {∑ j ∈ I, zeroSumCoord R n j} : Set (Proj _)) ↔
          x ∈ (ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) S)
            {∑ j ∈ I, zeroSumCoord S n j} : Set (Proj _)) := by
      have hI := IsHomogeneous.sum I (zeroSumCoord R n) 1 (fun j _ ↦ coord_homogeneous R n j)
      have hx := hq _ _ hI
      simp only [map_sum, map_coord] at hx
      exact Set.ext_iff.mp hx x
    simp only [Set.mem_preimage, subsumLocus]
    exact ⟨fun ⟨I, ha, hb, hx⟩ ↦ ⟨I, ha, hb, (h I).mp hx⟩,
      fun ⟨I, ha, hb, hx⟩ ↦ ⟨I, ha, hb, (h I).mpr hx⟩⟩

/-- Chart and scalar-extension properties of the projective model with its coordinate line. -/
public theorem model (k : Type) [Field k] [CharZero k]
    (n : ℕ) (hn : 2 ≤ n) :
    let X := Proj (homogeneousSubmodule (Fin n) k)
    let π := projection k n
    let D := coordinateBoundary k n
    let B := subsumLocus k n
    let Z := referenceDivisor k n
    Vojta.Projective π ∧ GeometricallyIntegral π ∧ 0 < topologicalKrullDim X ∧
      IsClosed (D ∪ B) ∧ D ∪ B ≠ Set.univ ∧ IsClosed D ∧
      (∃ H, Vojta.LineOf Z H) ∧ (∀ H, Vojta.LineOf Z H → Vojta.Ample H) ∧
      ∀ (k' : Type) [Field k'] [Algebra k k'],
        ∃ q : Proj (homogeneousSubmodule (Fin n) k') ⟶ X,
          IsPullback q (projection k' n) π (Spec.algebraMap k k') ∧
          q ⁻¹' D = coordinateBoundary k' n ∧ q ⁻¹' B = subsumLocus k' n ∧
          ∀ H, Vojta.LineOf Z H →
            Vojta.LineOf (referenceDivisor k' n) ((Scheme.Modules.pullback q).obj H) := by
  dsimp only
  obtain ⟨hUnion, hProper, hBoundary⟩ := proper_boundary_union k n hn
  obtain ⟨_, hLine, hAmple⟩ := reference_line k n hn
  refine ⟨model_projective k n, model_geometricallyIntegral k n (by omega), model_pos_dim k n hn,
    hUnion, hProper, hBoundary, hLine, hAmple, ?_⟩
  intro k' _ _
  obtain ⟨q, hsq, hZero⟩ := proj_scalar_change (Fin n) (algebraMap k k')
  obtain ⟨hD, hB⟩ := model_loci_preimage (algebraMap k k') n q hZero
  have hSupport :
      q ⁻¹' ((referenceDivisor k n).support : Set _) = (referenceDivisor k' n).support := by
    simp only [referenceDivisor, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    have h := hZero 1 (zeroSumCoord k n 0) (coord_homogeneous k n 0)
    rw [map_coord] at h
    exact h
  exact ⟨q, hsq, hD, hB, (reference_pullback n hn q hsq hSupport).2⟩

end AbcDConjecture.Threshold
