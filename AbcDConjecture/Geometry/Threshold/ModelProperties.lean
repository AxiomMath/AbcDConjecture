/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Hyperplane
public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.KrullDimension
import all AbcDConjecture.Geometry.Coordinate
import all AbcDConjecture.Geometry.Hyperplane
import AbcDConjecture.Geometry.Threshold.ChartRing
import AbcDConjecture.Geometry.Threshold.ProjBaseChange
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.Equiv
import Mathlib.AlgebraicGeometry.Geometrically.Basic
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Basic
import Mathlib.Topology.Sober

/-! # Geometry of the polynomial projective model -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def zeroPrime (R : Type*) [CommRing R] [IsDomain R] {ι : Type*} (i : ι) :
    ProjectiveSpectrum (homogeneousSubmodule ι R) where
  asHomogeneousIdeal := ⊥
  isPrime := by simpa using (Ideal.isPrime_bot : (⊥ : Ideal (MvPolynomial ι R)).IsPrime)
  not_irrelevant_le := by
    intro h
    have hm := h (HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule ι R)
      Nat.one_pos (isHomogeneous_X R i))
    change X i ∈ (⊥ : Ideal (MvPolynomial ι R)) at hm
    exact X_ne_zero i (Ideal.mem_bot.mp hm)

private theorem zeroPrime_mem_locus (R : Type*) [CommRing R] [IsDomain R] {ι : Type*}
    (i : ι) (f : MvPolynomial ι R) :
    zeroPrime R i ∈ ProjectiveSpectrum.zeroLocus (homogeneousSubmodule ι R) {f} ↔ f = 0 := by
  rw [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  change f ∈ (⊥ : Ideal (MvPolynomial ι R)) ↔ f = 0
  exact Ideal.mem_bot

private theorem coord_sum_ne_zero (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    (I : Finset (Fin (n + 1))) (hne : I.Nonempty) (hproper : I ≠ Finset.univ) :
    ∑ j ∈ I, zeroSumCoord R n j ≠ 0 := by
  have omit_zero (J : Finset (Fin (n + 1))) (hJ : J.Nonempty) (h0 : 0 ∉ J) :
      ∑ j ∈ J, zeroSumCoord R n j ≠ 0 := by
    obtain ⟨j, hj⟩ := hJ
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (fun h ↦ h0 (h ▸ hj))
    let v : Fin n → R := fun a ↦ if a = i then 1 else 0
    intro h
    have he := congrArg (eval v) h
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i.succ hj] at he
    · simp [zeroSumCoord, v] at he
    · intro b hb hbi
      obtain ⟨a, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (fun h ↦ h0 (h ▸ hb))
      have hai : a ≠ i := fun h ↦ hbi (congrArg Fin.succ h)
      simp [zeroSumCoord, v, hai]
  by_cases h0 : 0 ∈ I
  · intro h
    have huniv : ∑ j, zeroSumCoord R n j = 0 := by
      simp [Fin.sum_univ_succ, zeroSumCoord]
    have hc : Iᶜ.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      simpa using hproper
    apply omit_zero Iᶜ hc (by simpa using h0)
    simpa [h, huniv] using Finset.sum_add_sum_compl I (zeroSumCoord R n)
  · exact omit_zero I hne h0

/-- Over a domain, the coordinate boundary is closed, and its union with the subsum locus
is proper closed. -/
public theorem proper_boundary_union (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) (hn : 2 ≤ n) :
    IsClosed (coordinateBoundary R n ∪ subsumLocus R n) ∧
      coordinateBoundary R n ∪ subsumLocus R n ≠ Set.univ ∧ IsClosed (coordinateBoundary R n) := by
  have hD : IsClosed (coordinateBoundary R n) := ProjectiveSpectrum.isClosed_zeroLocus _ _
  have hB : IsClosed (subsumLocus R n) := by
    let Index := {I : Finset (Fin (n + 1)) // 2 ≤ I.card ∧ I.card < n}
    have heq : subsumLocus R n = ⋃ I : Index,
        ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) R)
          {∑ j ∈ I.val, zeroSumCoord R n j} := by
      ext x
      change ProjectiveSpectrum (homogeneousSubmodule (Fin n) R) at x
      simp only [subsumLocus]
      change _ ↔ x ∈ ⋃ I : Index, ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) R)
        {∑ j ∈ I.val, zeroSumCoord R n j}
      rw [Set.mem_iUnion]
      exact ⟨fun ⟨I, hI, hI', hx⟩ ↦ ⟨⟨I, hI, hI'⟩, hx⟩, fun ⟨I, hx⟩ ↦ ⟨I, I.2.1, I.2.2, hx⟩⟩
    rw [heq]
    exact isClosed_iUnion_of_finite fun _ ↦ ProjectiveSpectrum.isClosed_zeroLocus _ _
  refine ⟨hD.union hB, ?_, hD⟩
  let i : Fin n := ⟨0, by omega⟩
  intro h
  have hx : (zeroPrime R i : Proj _) ∈ coordinateBoundary R n ∪ subsumLocus R n :=
    h ▸ Set.mem_univ _
  rcases hx with hx | hx
  · change zeroPrime R i ∈ ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) R)
      {∏ j, zeroSumCoord R n j} at hx
    rw [zeroPrime_mem_locus] at hx
    refine (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_) hx
    have hproper : ({j} : Finset (Fin (n + 1))) ≠ Finset.univ := by
      intro he
      have := congrArg Finset.card he
      simp at this
      omega
    simpa using coord_sum_ne_zero R {j} (Finset.singleton_nonempty j) hproper
  · obtain ⟨I, hI, hI', hx⟩ := hx
    change zeroPrime R i ∈ ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) R)
      {∑ j ∈ I, zeroSumCoord R n j} at hx
    rw [zeroPrime_mem_locus] at hx
    refine coord_sum_ne_zero R I (Finset.card_pos.mp (by omega)) (fun he ↦ ?_) hx
    simp [he] at hI'

/-- The Proj of a polynomial ring over a domain with a nonempty set of variables is integral. -/
public theorem polynomial_proj_isIntegral (R : Type*) [CommRing R] [IsDomain R]
    (ι : Type*) [Nonempty ι] : IsIntegral (Proj (homogeneousSubmodule ι R)) := by
  let A := homogeneousSubmodule ι R
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  constructor
  · change IrreducibleSpace (ProjectiveSpectrum A)
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine (irreducibleSpace_def _).mpr (IsGenericPoint.isIrreducible (x := zeroPrime R i) ?_)
    refine isGenericPoint_def.mpr (Set.eq_univ_of_forall fun x ↦ ?_)
    exact (ProjectiveSpectrum.le_iff_mem_closure A (zeroPrime R i) x).mp
      (show (⊥ : HomogeneousIdeal A) ≤ x.asHomogeneousIdeal from bot_le)
  · let U := fun i : ι ↦ Proj.basicOpen A (X i)
    have hU : ⨆ i, U i = ⊤ := by
      refine Proj.iSup_basicOpen_eq_top' A X (fun i ↦ ⟨1, isHomogeneous_X R i⟩) ?_
      refine top_le_iff.mp ?_
      rintro p -
      induction p using MvPolynomial.induction_on with
      | C r =>
        exact Subalgebra.algebraMap_mem _ (⟨C r, isHomogeneous_C _ r⟩ : A 0)
      | add _ _ ha hb => exact add_mem ha hb
      | mul_X _ i ha => exact mul_mem ha (Algebra.subset_adjoin ⟨i, rfl⟩)
    let 𝒰 := (Proj A).openCoverOfIsOpenCover U hU
    apply (IsReduced.iff_of_openCover (Proj A) 𝒰).mpr
    intro i
    change ι at i
    obtain ⟨e, _, _⟩ := projective_chart R ι i
    let : IsDomain (HomogeneousLocalization.Away (homogeneousSubmodule ι R) (X i)) :=
      e.symm.toMulEquiv.isDomain _
    let chart := Proj.basicOpenIsoSpec (homogeneousSubmodule ι R) (X i)
      (isHomogeneous_X R i) Nat.one_pos
    change IsReduced (U i).toScheme
    have : IsIntegral (U i).toScheme := IsIntegral.of_isIso chart.inv
    infer_instance

/-- The structure morphism of the polynomial projective model over a commutative ring is
projective. -/
public theorem model_projective (R : Type) [CommRing R] (n : ℕ) :
    Vojta.Projective (projection R n) := by
  obtain ⟨q, hq, _⟩ := proj_scalar_change (Fin n) (Int.castRingHom R)
  let f := projection ℤ n
  let g := Spec.map (CommRingCat.ofHom (Int.castRingHom R))
  have hh : IsPullback q (projection R n) f g := hq
  refine ⟨Fin n, inferInstance, q, ?_⟩
  have hc := isProductOfIsTerminalIsPullback g f (projection R n) q specZIsTerminal hh.flip.isLimit
  let e := IsLimit.conePointUniqueUpToIso hc (prodIsProd _ _)
  have he : e.hom = prod.lift (projection R n) q := rfl
  rw [← he]
  infer_instance

/-- The structure morphism of the polynomial projective model is proper. -/
public theorem projection_isProper (R : Type) [CommRing R] (n : ℕ) :
    IsProper (projection R n) := by
  let A := homogeneousSubmodule (Fin n) R
  let : IsScalarTower R (A 0) (MvPolynomial (Fin n) R) :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := A 0) («A» := MvPolynomial (Fin n) R)
      fun _ ↦ rfl
  let : Algebra.FiniteType (A 0) (MvPolynomial (Fin n) R) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (A 0) _
  have h : Function.Bijective (algebraMap R (A 0)) := by
    refine ⟨fun a b h ↦ C_injective _ _ (congrArg Subtype.val h), ?_⟩
    rintro ⟨f, hf⟩
    have hf' : f ∈ (1 : Submodule R (MvPolynomial (Fin n) R)) := by
      simpa only [A, homogeneousSubmodule_zero] using hf
    obtain ⟨r, hr⟩ := Submodule.mem_one.mp hf'
    exact ⟨r, Subtype.ext hr⟩
  let e := (RingEquiv.ofBijective (algebraMap R (A 0)) h).toCommRingCatIso
  exact (inferInstance : IsProper (Proj.toSpecZero A ≫ Spec.map e.hom))

/-- Over a field, polynomial projective space with at least one variable is geometrically
integral. -/
public theorem model_geometricallyIntegral (k : Type) [Field k] (n : ℕ) (hn : 0 < n) :
    GeometricallyIntegral (projection k n) := by
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing]
  intro K _ _ Y f g hy
  obtain ⟨q, hq, _⟩ := proj_scalar_change (Fin n) (algebraMap k K)
  have hq' : IsPullback q (projection K n) (projection k n) (Spec.algebraMap k K) := hq
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let : IsIntegral (Proj (homogeneousSubmodule (Fin n) K)) := polynomial_proj_isIntegral K (Fin n)
  exact IsIntegral.of_isIso (hq'.isoPullback ≪≫ hy.isoPullback.symm).hom

/-- With at least two homogeneous variables over a field, the polynomial projective model
has positive topological Krull dimension. -/
public theorem model_pos_dim (k : Type*) [Field k] (n : ℕ) (hn : 2 ≤ n) :
    0 < topologicalKrullDim (Proj (homogeneousSubmodule (Fin n) k)) := by
  let i : Fin n := ⟨0, by omega⟩
  let A := homogeneousSubmodule (Fin n) k
  let U := Proj.basicOpen A (X i)
  let B := HomogeneousLocalization.Away A (X i)
  let chart := Proj.basicOpenIsoSpec A (X i) (isHomogeneous_X k i) Nat.one_pos
  have hd : topologicalKrullDim (U : Set (Proj A)) = ringKrullDim B := by
    exact ((Scheme.homeoOfIso chart).isHomeomorph.topologicalKrullDim_eq).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim B)
  obtain ⟨e, _, _⟩ := projective_chart k (Fin n) i
  have hbound := ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial
    (R := k) {j : Fin n // j ≠ i}
  rw [ringKrullDim_eq_zero_of_field, zero_add, ringKrullDim_eq_of_ringEquiv e, ← hd] at hbound
  let : Nonempty {j : Fin n // j ≠ i} := ⟨⟨⟨1, by omega⟩, fun h ↦ by
    have hh := congrArg Fin.val h
    contradiction⟩⟩
  exact lt_of_lt_of_le (by exact_mod_cast Nat.card_pos (α := {j : Fin n // j ≠ i}))
    (hbound.trans (topologicalKrullDim_subspace_le (Proj A) U))

end AbcDConjecture.Threshold
