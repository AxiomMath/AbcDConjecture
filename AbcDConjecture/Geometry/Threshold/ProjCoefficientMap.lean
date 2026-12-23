/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations

/-! # Coefficient maps and the variable charts of polynomial projective spectra -/

@[expose] public section

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace AbcDConjecture.Threshold.ProjCoefficientChange

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {ι R S : Type u} [CommRing R] [CommRing S]

/-- Coefficient change as a homomorphism for the total-degree gradings. -/
noncomputable def gradedMap (φ : R →+* S) :
    homogeneousSubmodule ι R →+*ᵍ homogeneousSubmodule ι S where
  toRingHom := MvPolynomial.map φ
  map_mem h := IsHomogeneous.map h φ

@[simp] lemma gradedMap_apply (φ : R →+* S) (f : MvPolynomial ι R) :
    gradedMap φ f = MvPolynomial.map φ f := rfl

/-- The irrelevant ideal of the total-degree grading is contained in the variable ideal. -/
lemma irrelevant_le_span_X :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule ι R)).toIdeal ≤
      Ideal.span (Set.range (X : ι → MvPolynomial ι R)) := by
  refine (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun n hn f hf ↦ ?_
  apply Ideal.pow_le_self hn.ne'
  rw [Ideal.span_pow_eq_map_homogeneousSubmodule]
  refine ⟨map C f, (show f.IsHomogeneous n from hf).map C, ?_⟩
  change aeval X (map C f) = f
  rw [aeval_def, eval₂_map]
  change eval₂ ((RingHom.id (MvPolynomial ι R)).comp C) X f = f
  rw [RingHom.id_comp]
  exact aeval_X_left_apply f

/-- The coefficient map sends the variables to the variables, so its image generates the
irrelevant ideal. -/
lemma irrelevant_le_map (φ : R →+* S) :
    HomogeneousIdeal.irrelevant (homogeneousSubmodule ι S) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule ι R)).map (gradedMap φ) := by
  apply toIdeal_le_toIdeal_iff.mp
  rw [HomogeneousIdeal.toIdeal_map]
  refine irrelevant_le_span_X.trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  have hi : X i ∈ (HomogeneousIdeal.irrelevant (homogeneousSubmodule ι R)).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule ι R) (Nat.zero_lt_succ 0)
      (isHomogeneous_X R i)
  have hi' := Ideal.mem_map_of_mem (gradedMap (ι := ι) φ).toRingHom hi
  change X i ∈ Ideal.map (gradedMap (ι := ι) φ).toRingHom _
  simpa only [GradedRingHom.coe_toRingHom, gradedMap_apply, MvPolynomial.map_X] using hi'

/-- The affine open cover whose charts are the nonvanishing loci of the variables. -/
noncomputable def variableCover (R : Type u) [CommRing R] (ι : Type u) :
    (Proj (homogeneousSubmodule ι R)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (homogeneousSubmodule ι R) X
    (isHomogeneous_X R) (fun _ ↦ Nat.zero_lt_succ 0) irrelevant_le_span_X

/-- On points the coefficient-change morphism contracts homogeneous ideals. -/
lemma preimage_zeroLocus (φ : R →+* S) (f : MvPolynomial ι R) :
    Proj.map (gradedMap φ) (irrelevant_le_map φ) ⁻¹'
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule ι R) {f} =
    ProjectiveSpectrum.zeroLocus (homogeneousSubmodule ι S) {MvPolynomial.map φ f} := by
  ext p
  change ProjectiveSpectrum (homogeneousSubmodule ι S) at p
  change ProjectiveSpectrum.comapFun (gradedMap φ) (irrelevant_le_map φ) p ∈
    ProjectiveSpectrum.zeroLocus (homogeneousSubmodule ι R) {f} ↔
      p ∈ ProjectiveSpectrum.zeroLocus (homogeneousSubmodule ι S) {MvPolynomial.map φ f}
  rw [ProjectiveSpectrum.mem_zeroLocus, ProjectiveSpectrum.mem_zeroLocus,
    Set.singleton_subset_iff, Set.singleton_subset_iff]
  rfl

end AbcDConjecture.Threshold.ProjCoefficientChange
