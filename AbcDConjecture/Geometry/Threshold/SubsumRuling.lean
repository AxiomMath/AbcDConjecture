/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Geometry.Hyperplane
public import AbcDConjecture.Vojta.Statements
import all AbcDConjecture.Geometry.Coordinate
import all AbcDConjecture.Geometry.Hyperplane
import AbcDConjecture.Geometry.Threshold.BlockScaling
import AbcDConjecture.Geometry.Threshold.ChartRing
import AbcDConjecture.Geometry.Threshold.MarkedLine
import AbcDConjecture.Geometry.Threshold.MarkedLineResolution
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionComparison
import AbcDConjecture.Vojta.Geometry.Exceptional.Comparison
import AbcDConjecture.Vojta.Geometry.Exceptional.ResolutionIndependence
import AbcDConjecture.Vojta.Geometry.Logarithmic.Discrepancy
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # An exceptional line through each geometric closed subsum point -/

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped BigOperators

noncomputable section

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

section GradedProj

universe u

variable {A B σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

private theorem homogeneous_preimage (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f)
    {d : ℕ} {b : B} (hb : b ∈ ℬ d) : ∃ a ∈ 𝒜 d, f a = b := by
  obtain ⟨a, rfl⟩ := hf b
  refine ⟨DirectSum.decompose 𝒜 a d, SetLike.coe_mem _, ?_⟩
  rw [f.map_directSumDecompose]
  exact DirectSum.decompose_of_mem_same ℬ hb

private theorem irrelevant_le_map_of_surjective (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f := by
  apply toIdeal_le_toIdeal_iff.mp
  rw [HomogeneousIdeal.toIdeal_map]
  refine (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun d hd b hb ↦ ?_
  obtain ⟨a, ha, rfl⟩ := homogeneous_preimage f hf (show b ∈ ℬ d from hb)
  exact Ideal.mem_map_of_mem f.toRingHom (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd ha)

private theorem awayMap_surjective (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f)
    {d : ℕ} {s : A} (hs : s ∈ 𝒜 d) :
    Function.Surjective (HomogeneousLocalization.Away.map f s) := by
  intro y
  obtain ⟨n, b, hb, rfl⟩ := HomogeneousLocalization.Away.mk_surjective ℬ (f.map_mem hs) y
  obtain ⟨a, ha, rfl⟩ := homogeneous_preimage f hf hb
  exact ⟨HomogeneousLocalization.Away.mk 𝒜 hs n a ha, HomogeneousLocalization.Away.map_mk ..⟩

/-- A surjective graded ring map induces a closed immersion on projective spectra. -/
private theorem projMap_closedImmersion (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    IsClosedImmersion (Proj.map f (irrelevant_le_map_of_surjective f hf)) := by
  let h := irrelevant_le_map_of_surjective f hf
  let z : (Σ d : {d : ℕ // 0 < d}, 𝒜 d.val) → A := fun i ↦ i.2
  have hspan : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Ideal.span (Set.range z) := by
    refine (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun d hd a ha ↦ ?_
    exact Ideal.subset_span ⟨⟨⟨d, hd⟩, ⟨a, ha⟩⟩, rfl⟩
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
    (fun i ↦ Proj.basicOpen 𝒜 (z i)) (Proj.iSup_basicOpen_eq_top 𝒜 z hspan) fun i ↦ ?_
  let s := z i
  have hs : s ∈ 𝒜 i.1.val := i.2.property
  have hd : 0 < i.1.val := i.1.property
  change IsClosedImmersion ((Proj.map f h) ∣_ Proj.basicOpen 𝒜 s)
  rw [← Scheme.Hom.resLE_eq_morphismRestrict]
  let eA := Proj.basicOpenIsoSpec 𝒜 s hs hd
  let eB := Proj.basicOpenIsoSpec ℬ (f s) (f.map_mem hs) hd
  let m := Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f s))
  let r := (Proj.map f h).resLE (Proj.basicOpen 𝒜 s) (Proj.basicOpen ℬ (f s)) le_rfl
  have he : eB.inv ≫ r = m ≫ eA.inv := by
    rw [← cancel_mono (Proj.basicOpen 𝒜 s).ι]
    simp only [Category.assoc]
    rw [show r ≫ (Proj.basicOpen 𝒜 s).ι = (Proj.basicOpen ℬ (f s)).ι ≫ Proj.map f h
      from (Proj.ι_comp_map f h s).symm]
    dsimp only [eB, eA, m]
    rw [Proj.basicOpenIsoSpec_inv_ι_assoc, Proj.basicOpenIsoSpec_inv_ι]
    exact Proj.awayι_comp_map f h hd s hs
  change IsClosedImmersion r
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion eB.inv, he]
  let : IsClosedImmersion m := IsClosedImmersion.spec_of_surjective _ (awayMap_surjective f hf hs)
  infer_instance

end GradedProj

section BlockLine

variable {k : Type} [Field k] {n : ℕ}

private def blockVariable (I : Finset (Fin (n + 1))) (j : Fin (n + 1)) : Fin 2 :=
  if j ∈ I then 0 else 1

private def blockForm (I : Finset (Fin (n + 1))) (p : Fin (n + 1) → k)
    (j : Fin (n + 1)) : MvPolynomial (Fin 2) k := C (p j) * X (blockVariable I j)

private theorem sum_blockForm (I : Finset (Fin (n + 1))) (p : Fin (n + 1) → k)
    (hp : ∀ j, p j ≠ 0) (hI : I.Nonempty) (hIc : Iᶜ.Nonempty)
    (hs : ∑ j ∈ I, p j = 0) (ht : ∑ j ∈ Iᶜ, p j = 0) : ∑ j, blockForm I p j = 0 := by
  let R := MvPolynomial (Fin 2) k
  let f := algebraMap R (FractionRing R)
  let c : k →+* FractionRing R := f.comp C
  have hf : Function.Injective f := IsFractionRing.injective R _
  have hc : Function.Injective c := hf.comp (C_injective (Fin 2) k)
  have hs' : ∑ j ∈ I, c (p j) = 0 := by rw [← map_sum, hs, map_zero]
  have ht' : ∑ j ∈ Iᶜ, c (p j) = 0 := by rw [← map_sum, ht, map_zero]
  have h := (block_scaling I hI hIc (fun j ↦ c (p j))
    (fun j hz ↦ hp j (hc (hz.trans (map_zero c).symm))) hs' ht'
    (f (X 0)) (f (X 1))).1
  apply hf
  rw [map_sum, map_zero]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
  by_cases hj : j ∈ I <;>
    simp [blockForm, blockVariable, hj, c, mul_comm]

private def blockMap (I : Finset (Fin (n + 1))) (p : Fin (n + 1) → k) :
    homogeneousSubmodule (Fin n) k →+*ᵍ homogeneousSubmodule (Fin 2) k where
  toRingHom := eval₂Hom C (fun j ↦ blockForm I p j.succ)
  map_mem {d a} ha := by
    have h := (mem_homogeneousSubmodule d a).mp ha
    exact (mem_homogeneousSubmodule d _).mpr (by
      simpa only [coe_eval₂Hom, one_mul] using h.eval₂ C (fun j ↦ blockForm I p j.succ)
        (isHomogeneous_C _) (fun j ↦ isHomogeneous_C_mul_X _ _))

private theorem blockMap_C (I : Finset (Fin (n + 1))) (p : Fin (n + 1) → k) (a : k) :
    blockMap I p (C a) = C a := eval₂_C _ _ _

private theorem blockMap_X (I : Finset (Fin (n + 1))) (p : Fin (n + 1) → k) (j : Fin n) :
    blockMap I p (X j) = blockForm I p j.succ := eval₂_X _ _ _

private theorem blockMap_coord (I : Finset (Fin (n + 1))) (p : Fin (n + 1) → k)
    (hp : ∀ j, p j ≠ 0) (hI : I.Nonempty) (hIc : Iᶜ.Nonempty)
    (hs : ∑ j ∈ I, p j = 0) (ht : ∑ j ∈ Iᶜ, p j = 0) (j : Fin (n + 1)) :
    blockMap I p (zeroSumCoord k n j) = blockForm I p j := by
  refine Fin.cases ?_ (blockMap_X I p) j
  have h := sum_blockForm I p hp hI hIc hs ht
  rw [Fin.sum_univ_succ] at h
  change blockMap I p (-(∑ j : Fin n, X j)) = blockForm I p 0
  rw [map_neg, map_sum]
  simp only [blockMap_X]
  exact neg_eq_of_add_eq_zero_right (by rwa [add_comm])

private theorem blockVariable_surjective (I : Finset (Fin (n + 1)))
    (hI : 2 ≤ I.card) (hIc : 2 ≤ Iᶜ.card) :
    Function.Surjective (fun j : Fin n ↦ blockVariable I j.succ) := by
  obtain ⟨a, ha, ha0⟩ := Finset.exists_mem_ne (show 1 < I.card by omega) (0 : Fin (n + 1))
  obtain ⟨b, hb, hb0⟩ := Finset.exists_mem_ne (show 1 < Iᶜ.card by omega) (0 : Fin (n + 1))
  obtain ⟨a, rfl⟩ := Fin.exists_succ_eq_of_ne_zero ha0
  obtain ⟨b, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hb0
  exact Fin.forall_fin_two.mpr ⟨⟨a, by simp [blockVariable, ha]⟩,
    ⟨b, by simp [blockVariable, Finset.mem_compl.mp hb]⟩⟩

private theorem blockMap_surjective (I : Finset (Fin (n + 1))) (p : Fin (n + 1) → k)
    (hp : ∀ j, p j ≠ 0) (hI : 2 ≤ I.card) (hIc : 2 ≤ Iᶜ.card) :
    Function.Surjective (blockMap I p) := by
  intro q
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨C a, blockMap_C I p a⟩
  | add q₁ q₂ h₁ h₂ =>
    obtain ⟨a₁, rfl⟩ := h₁
    obtain ⟨a₂, rfl⟩ := h₂
    exact ⟨a₁ + a₂, map_add (blockMap I p) _ _⟩
  | mul_X q i hq =>
    obtain ⟨a, rfl⟩ := hq
    obtain ⟨j, hj⟩ := blockVariable_surjective I hI hIc i
    change blockVariable I j.succ = i at hj
    refine ⟨a * (C (p j.succ)⁻¹ * X j), ?_⟩
    rw [map_mul, map_mul, blockMap_C, blockMap_X, blockForm, hj, ← mul_assoc (C _),
      ← map_mul C, inv_mul_cancel₀ (hp _), map_one, one_mul]

private def blockLine (I : Finset (Fin (n + 1))) (p : Fin (n + 1) → k)
    (hp : ∀ j, p j ≠ 0) (hI : 2 ≤ I.card) (hIc : 2 ≤ Iᶜ.card) :
    Proj (homogeneousSubmodule (Fin 2) k) ⟶ Proj (homogeneousSubmodule (Fin n) k) :=
  Proj.map (blockMap I p) (irrelevant_le_map_of_surjective _ (blockMap_surjective I p hp hI hIc))

private theorem blockLine_projection (I : Finset (Fin (n + 1))) (p : Fin (n + 1) → k)
    (hp : ∀ j, p j ≠ 0) (hI : 2 ≤ I.card) (hIc : 2 ≤ Iᶜ.card) :
    blockLine I p hp hI hIc ≫ projection k n = projection k 2 := by
  let A := homogeneousSubmodule (Fin n) k
  let B := homogeneousSubmodule (Fin 2) k
  let f := blockMap I p
  let h := irrelevant_le_map_of_surjective f (blockMap_surjective I p hp hI hIc)
  change Proj.map f h ≫ projection k n = projection k 2
  refine (Proj.mapAffineOpenCover f h).openCover.hom_ext _ _ fun j ↦ ?_
  let s : MvPolynomial (Fin n) k := j.2
  have hd : 0 < j.1.1 := j.1.2
  have hs : s ∈ A j.1.1 := j.2.2
  change Proj.awayι B (f s) (f.map_mem hs) hd ≫ Proj.map f h ≫ projection k n =
    Proj.awayι B (f s) (f.map_mem hs) hd ≫ projection k 2
  rw [Proj.awayι_comp_map_assoc f h hd s hs]
  simp only [projection, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change _ = Proj.awayι B (f s) (f.map_mem hs) hd ≫
    Proj.toSpecZero B ≫ Spec.map (CommRingCat.ofHom (algebraMap k (B 0)))
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun g : k →+* HomogeneousLocalization.Away B (f s) ↦
    Spec.map (CommRingCat.ofHom g))
  apply RingHom.ext
  intro r
  change HomogeneousLocalization.Away.map f s (HomogeneousLocalization.fromZeroRingHom A _
    (algebraMap k (A 0) r)) = HomogeneousLocalization.fromZeroRingHom B _ (algebraMap k (B 0) r)
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.fromZeroRingHom, HomogeneousLocalization.Away.map]
  change Localization.mk (f (C r)) _ = Localization.mk (C r) _
  rw [show f (C r) = C r from blockMap_C I p r]
  congr 1
  exact Subtype.ext (map_one f)

private theorem blockLine_closedImmersion (I : Finset (Fin (n + 1))) (p : Fin (n + 1) → k)
    (hp : ∀ j, p j ≠ 0) (hI : 2 ≤ I.card) (hIc : 2 ≤ Iᶜ.card) :
    IsClosedImmersion (blockLine I p hp hI hIc) :=
  projMap_closedImmersion _ (blockMap_surjective I p hp hI hIc)

/-- The inverse image of the coordinate boundary is exactly the two coordinate endpoints. -/
private theorem blockLine_boundary (I : Finset (Fin (n + 1))) (p : Fin (n + 1) → k)
    (hp : ∀ j, p j ≠ 0) (hI : 2 ≤ I.card) (hIc : 2 ≤ Iᶜ.card)
    (hs : ∑ j ∈ I, p j = 0) (ht : ∑ j ∈ Iᶜ, p j = 0) :
    blockLine I p hp hI hIc ⁻¹' coordinateBoundary k n =
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin 2) k) {X (0 : Fin 2)} ∪
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin 2) k) {X (1 : Fin 2)} := by
  ext x
  let f := blockMap I p
  let h := irrelevant_le_map_of_surjective f (blockMap_surjective I p hp hI hIc)
  change ProjectiveSpectrum (homogeneousSubmodule (Fin 2) k) at x
  change ProjectiveSpectrum.comapFun f h x ∈
    ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) k) {∏ j, zeroSumCoord k n j} ↔
      x ∈ ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin 2) k) {X (0 : Fin 2)} ∨
      x ∈ ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin 2) k) {X (1 : Fin 2)}
  rw [ProjectiveSpectrum.mem_zeroLocus, ProjectiveSpectrum.mem_zeroLocus,
    ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff, Set.singleton_subset_iff,
    Set.singleton_subset_iff]
  let P := x.asHomogeneousIdeal.toIdeal
  let : P.IsPrime := x.isPrime
  change blockMap I p (∏ j, zeroSumCoord k n j) ∈ P ↔ X (0 : Fin 2) ∈ P ∨ X (1 : Fin 2) ∈ P
  rw [map_prod, Ideal.IsPrime.prod_mem_iff]
  have hmem (j : Fin (n + 1)) : blockMap I p (zeroSumCoord k n j) ∈ P ↔
      X (blockVariable I j) ∈ P := by
    rw [blockMap_coord I p hp (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hs ht,
      blockForm, x.isPrime.mul_mem_iff_mem_or_mem]
    have hn : C (p j) ∉ P := fun h ↦ x.isPrime.ne_top
      (P.eq_top_of_isUnit_mem h ((isUnit_iff_ne_zero.mpr (hp j)).map C))
    change C (p j) ∈ P ∨ X (blockVariable I j) ∈ P ↔ X (blockVariable I j) ∈ P
    simp only [hn, false_or]
  constructor
  · rintro ⟨j, _, hj⟩
    have hj' := (hmem j).mp hj
    by_cases h : j ∈ I
    · exact Or.inl (by simpa [blockVariable, h] using hj')
    · exact Or.inr (by simpa [blockVariable, h] using hj')
  · have aux (i : Fin 2) (hi : X i ∈ P) :
        ∃ j ∈ Finset.univ, blockMap I p (zeroSumCoord k n j) ∈ P := by
      obtain ⟨j, hj⟩ := blockVariable_surjective I hI hIc i
      change blockVariable I j.succ = i at hj
      exact ⟨j.succ, Finset.mem_univ _, (hmem _).mpr (by rwa [hj])⟩
    intro h
    exact h.elim (aux 0) (aux 1)

end BlockLine

section PointCoordinates

open HomogeneousLocalization

variable {k ι : Type} [Field k]

local notation "A" => homogeneousSubmodule ι k
local notation "P" => MvPolynomial ι k

private def evalAway (i : ι) (v : ι → k) (hv : v i = 1) : Away A (X i) →+* k :=
  (IsLocalization.Away.lift (S := Localization.Away (X i : P)) (g := eval v) (X i)
    (by rw [eval_X, hv]; exact isUnit_one)).comp (algebraMap _ _)

private theorem evalAway_mk (i : ι) (v : ι → k) (hv : v i = 1)
    (z : NumDenSameDeg A (Submonoid.powers (X i : P))) :
    evalAway i v hv (HomogeneousLocalization.mk z) = eval v z.num := by
  have hz : eval v z.den = 1 := by
    obtain ⟨d, hd⟩ := z.den_mem
    rw [← hd, map_pow, eval_X, hv, one_pow]
  have hu : IsUnit (eval v (X i)) := by rw [eval_X, hv]; exact isUnit_one
  change IsLocalization.Away.lift (S := Localization.Away (X i : P)) (g := eval v) (X i) hu
    (HomogeneousLocalization.mk z).val = _
  rw [val_mk, Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  change eval v z.num = eval v z.den * eval v z.num
  rw [hz, one_mul]

private theorem evalAway_constant (i : ι) (v : ι → k) (hv : v i = 1) (r : k) :
    evalAway i v hv (algebraMap (A 0) (Away A (X i)) (algebraMap k (A 0) r)) = r := by
  let D := Away A (X i)
  let L := Localization.Away (X i : P)
  have hu : IsUnit (eval v (X i)) := by rw [eval_X, hv]; exact isUnit_one
  change IsLocalization.Away.lift (S := L) (g := eval v) (X i) hu
    (algebraMap D L (algebraMap (A 0) D (algebraMap k (A 0) r))) = _
  rw [← IsScalarTower.algebraMap_apply (A 0) D L, IsScalarTower.algebraMap_apply (A 0) P L,
    SetLike.GradeZero.algebraMap_apply, SetLike.GradeZero.coe_algebraMap]
  change IsLocalization.Away.lift (S := L) (g := eval v) (X i) hu (algebraMap P L (C r)) = _
  rw [IsLocalization.Away.lift_eq, eval_C]

private theorem chart_mem_homogeneous (i : ι) (x : (Proj.basicOpen A (X i)).toScheme)
    {d : ℕ} {g : P} (hg : g.IsHomogeneous d) :
    let hXi : (X i : P) ∈ A 1 := isHomogeneous_X k i
    let y : PrimeSpectrum (Away A (X i)) := (Proj.basicOpenIsoSpec A (X i) hXi Nat.one_pos).hom x
    Away.mk A hXi d g (by simpa only [smul_eq_mul, mul_one] using
      (mem_homogeneousSubmodule d g).mpr hg) ∈ y.asIdeal ↔
      g ∈ (show ProjectiveSpectrum A from x.val).asHomogeneousIdeal := by
  intro hXi y
  exact ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply A x _

/-- A closed point in the `i`-th chart has coordinates normalized to `v i = 1`. -/
private theorem normalized_coordinates [IsAlgClosed k] [Finite ι] (i : ι) (x : Proj A)
    (hx : IsClosed {x}) (hi : x ∈ Proj.basicOpen A (X i)) :
    ∃ v : ι → k, v i = 1 ∧ ∀ (d : ℕ) (g : P), g.IsHomogeneous d →
      (g ∈ (show ProjectiveSpectrum A from x).asHomogeneousIdeal ↔ eval v g = 0) := by
  classical
  let D := Away A (X i)
  let x' : (Proj.basicOpen A (X i)).toScheme := ⟨x, hi⟩
  let E := Proj.basicOpenIsoSpec A (X i) (isHomogeneous_X k i) Nat.one_pos
  let y : PrimeSpectrum D := E.hom x'
  have hx' : IsClosed {x'} := by
    have h := hx.preimage (Proj.basicOpen A (X i)).ι.continuous
    change IsClosed (Subtype.val ⁻¹' {x}) at h
    have he : ({x'} : Set (Proj.basicOpen A (X i)).toScheme) = Subtype.val ⁻¹' {x} := by
      ext q
      change q = x' ↔ q.val = x
      exact Subtype.ext_iff
    rwa [he]
  have hy : IsClosed ({y} : Set (PrimeSpectrum D)) := by
    change IsClosed ({E.hom x'} : Set (Spec (.of D)))
    simpa only [Set.image_singleton, Scheme.Hom.homeomorph_apply] using
      E.hom.homeomorph.isClosedMap {x'} hx'
  obtain ⟨e, eC, eX⟩ := projective_chart k ι i
  let z : PrimeSpectrum (MvPolynomial {j : ι // j ≠ i} k) := PrimeSpectrum.comap e.toRingHom y
  have hz : IsClosed {z} :=
    PrimeSpectrum.comap_singleton_isClosed_of_surjective D e.toRingHom e.surjective y hy
  have hmax : z.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal z).mp hz
  obtain ⟨w, hw⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hmax
  let v (j : ι) := if h : j = i then 1 else w ⟨j, h⟩
  have hv : v i = 1 := by simp [v]
  have hcomp : (evalAway i v hv).comp e.toRingHom = eval w := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change evalAway i v hv (e (C r)) = eval w (C r)
      rw [eC, evalAway_constant, eval_C]
    · intro j
      change evalAway i v hv (e (X j)) = eval w (X j)
      rw [eX, evalAway_mk]
      change eval v (X j.val) = eval w (X j)
      simp [v, j.property]
  have hmem (a : D) : a ∈ y.asIdeal ↔ evalAway i v hv a = 0 := by
    obtain ⟨b, rfl⟩ := e.surjective a
    change b ∈ z.asIdeal ↔ ((evalAway i v hv).comp e.toRingHom) b = 0
    rw [hcomp, hw, mem_vanishingIdeal_singleton_iff]
    rfl
  refine ⟨v, hv, fun d g hg ↦ ?_⟩
  refine (chart_mem_homogeneous i x' hg).symm.trans ?_
  change _ ∈ y.asIdeal ↔ _
  rw [hmem]
  change evalAway i v hv (HomogeneousLocalization.mk _) = 0 ↔ _
  rw [evalAway_mk]

private theorem point_of_normalized_coordinates (i : ι) (v : ι → k) (hv : v i = 1) :
    ∃ x : (Proj.basicOpen A (X i)).toScheme, ∀ (d : ℕ) (g : P), g.IsHomogeneous d →
      (g ∈ (show ProjectiveSpectrum A from x.val).asHomogeneousIdeal ↔ eval v g = 0) := by
  let e := Proj.basicOpenIsoSpec A (X i) (isHomogeneous_X k i) Nat.one_pos
  let y : PrimeSpectrum (Away A (X i)) := ⟨RingHom.ker (evalAway i v hv), RingHom.ker_isPrime _⟩
  let x : (Proj.basicOpen A (X i)).toScheme := e.hom.homeomorph.symm y
  have he : e.hom x = y := e.hom.homeomorph.apply_symm_apply y
  refine ⟨x, fun d g hg ↦ ?_⟩
  refine (chart_mem_homogeneous i x hg).symm.trans ?_
  change _ ∈ (e.hom x : PrimeSpectrum _).asIdeal ↔ _
  rw [he]
  change evalAway i v hv (HomogeneousLocalization.mk _) = 0 ↔ _
  rw [evalAway_mk]

private theorem projectivePoint_ext (x y : ProjectiveSpectrum A)
    (h : ∀ (d : ℕ) (g : P), g.IsHomogeneous d →
      (g ∈ x.asHomogeneousIdeal ↔ g ∈ y.asHomogeneousIdeal)) : x = y := by
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.toIdeal_injective
  ext g
  rw [mem_iff_homogeneousComponent_mem x.asHomogeneousIdeal.isHomogeneous,
    mem_iff_homogeneousComponent_mem y.asHomogeneousIdeal.isHomogeneous]
  exact forall_congr' fun d ↦
    h d _ ((mem_homogeneousSubmodule _ _).mp (homogeneousComponent_mem _ _))

end PointCoordinates

/-- The parameter point `(1 : 1)` maps to the original point. -/
private theorem blockLine_contains {k : Type} [Field k] {n : ℕ}
    (I : Finset (Fin (n + 1))) (p : Fin (n + 1) → k) (hp : ∀ j, p j ≠ 0)
    (hI : 2 ≤ I.card) (hIc : 2 ≤ Iᶜ.card) (x : Proj (homogeneousSubmodule (Fin n) k))
    (h : ∀ (d : ℕ) (g : MvPolynomial (Fin n) k), g.IsHomogeneous d →
      (g ∈ (show ProjectiveSpectrum _ from x).asHomogeneousIdeal ↔
        eval (fun j : Fin n ↦ p j.succ) g = 0)) :
    x ∈ Set.range (blockLine I p hp hI hIc) := by
  let v : Fin 2 → k := fun _ ↦ 1
  obtain ⟨q, hq⟩ := point_of_normalized_coordinates (0 : Fin 2) v rfl
  refine ⟨q.val, ?_⟩
  apply projectivePoint_ext
  intro d g hg
  change blockMap I p g ∈ (show ProjectiveSpectrum _ from q.val).asHomogeneousIdeal ↔ _
  have h'g := (blockMap I p).map_mem (show g ∈ homogeneousSubmodule (Fin n) k d from hg)
  have he : (eval v).comp (blockMap I p).toRingHom = eval (fun j : Fin n ↦ p j.succ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change eval v (blockMap I p (C r)) = eval (fun j : Fin n ↦ p j.succ) (C r)
      rw [blockMap_C, eval_C, eval_C]
    · intro j
      change eval v (blockMap I p (X j)) = eval (fun j : Fin n ↦ p j.succ) (X j)
      rw [blockMap_X, blockForm, map_mul, eval_X, eval_C, eval_X]
      exact mul_one _
  exact (hq d _ h'g).trans <|
    (iff_of_eq (congrArg (· = 0) (RingHom.congr_fun he g))).trans (h d g hg).symm

private theorem zeroSumCoord_homogeneous (k : Type) [Field k] (n : ℕ) (j : Fin (n + 1)) :
    (zeroSumCoord k n j).IsHomogeneous 1 := by
  refine Fin.cases ?_ (isHomogeneous_X k) j
  change -(∑ j : Fin n, X j) ∈ homogeneousSubmodule (Fin n) k 1
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ ↦ isHomogeneous_X k j)

private theorem variable_charts_cover (k : Type) [Field k] (ι : Type) :
    ⨆ i : ι, Proj.basicOpen (homogeneousSubmodule ι k) (X i) = ⊤ := by
  let A := homogeneousSubmodule ι k
  refine Proj.iSup_basicOpen_eq_top' A X (fun i ↦ ⟨1, isHomogeneous_X k i⟩) ?_
  apply top_unique
  rintro g -
  induction g using MvPolynomial.induction_on with
  | C r => exact Subalgebra.algebraMap_mem _ (⟨C r, isHomogeneous_C _ r⟩ : A 0)
  | add _ _ ha hb => exact add_mem ha hb
  | mul_X _ i ha => exact mul_mem ha (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- On the projective line the vanishing locus of a coordinate is one closed point. -/
private theorem endpoint_singleton (k : Type) [Field k] (i j : Fin 2) (hji : j ≠ i) :
    ∃ x : (Proj.basicOpen (homogeneousSubmodule (Fin 2) k) (X i)).toScheme,
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin 2) k) {X j} = {x.val} := by
  classical
  let A := homogeneousSubmodule (Fin 2) k
  let D := HomogeneousLocalization.Away A (X i)
  let v (a : Fin 2) : k := if a = i then 1 else 0
  have hv : v i = 1 := by simp [v]
  have hvj : v j = 0 := by simp [v, hji]
  obtain ⟨x, hx⟩ := point_of_normalized_coordinates i v hv
  refine ⟨x, ?_⟩
  let U := Proj.basicOpen A (X i)
  let E := Proj.basicOpenIsoSpec A (X i) (isHomogeneous_X k i) Nat.one_pos
  obtain ⟨e, _, eX⟩ := projective_chart k (Fin 2) i
  let w : {a : Fin 2 // a ≠ i} → k := fun _ ↦ 0
  let K := RingHom.ker (eval w)
  have hK : K.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun r ↦ ⟨C r, eval_C _⟩
  have onlyOther (t : {a : Fin 2 // a ≠ i}) : t.val = j := by
    have ht : t.val.val ≠ i.val := fun h ↦ t.property (Fin.ext h)
    have hj : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
    apply Fin.ext
    omega
  have chart_eval_zero (a : U.toScheme)
      (ha : X j ∈ (show ProjectiveSpectrum A from a.val).asHomogeneousIdeal) :
      (PrimeSpectrum.comap e.toRingHom (E.hom a : PrimeSpectrum D)).asIdeal = K := by
    let q : PrimeSpectrum D := E.hom a
    let Q := (PrimeSpectrum.comap e.toRingHom q).asIdeal
    have hQX (t : {a : Fin 2 // a ≠ i}) : X t ∈ Q := by
      change e (X t) ∈ q.asIdeal
      rw [eX]
      have ht : X t.val ∈ (show ProjectiveSpectrum A from a.val).asHomogeneousIdeal := by
        rwa [onlyOther t]
      exact (ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply A a _).mpr ht
    symm
    refine hK.eq_of_le (PrimeSpectrum.comap e.toRingHom q).isPrime.ne_top ?_
    have hdiff (g : MvPolynomial {a : Fin 2 // a ≠ i} k) : g - C (eval w g) ∈ Q := by
      induction g using MvPolynomial.induction_on with
      | C r => rw [eval_C, sub_self]; exact Q.zero_mem
      | add g h hg hh => rw [map_add, map_add, add_sub_add_comm]; exact Q.add_mem hg hh
      | mul_X g t hg =>
        have hw : eval w (X t) = 0 := eval_X t
        rw [map_mul, hw, mul_zero, map_zero, sub_zero]
        exact Q.mul_mem_left _ (hQX t)
    intro g hg
    have heval : eval w g = 0 := hg
    simpa only [heval, map_zero, sub_zero] using hdiff g
  have hxj : X j ∈ (show ProjectiveSpectrum A from x.val).asHomogeneousIdeal :=
    (hx 1 _ (isHomogeneous_X k j)).mpr ((eval_X j).trans hvj)
  ext a
  let x₀ : ProjectiveSpectrum A := x.val
  change a ∈ ProjectiveSpectrum.zeroLocus A {X j} ↔ a = x₀
  rw [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  constructor
  · intro ha
    have haU : a ∈ U := by
      change X i ∉ a.asHomogeneousIdeal
      have hb : a ∈ ⨆ t : Fin 2, Proj.basicOpen A (X t) :=
        (variable_charts_cover k (Fin 2)).symm ▸ Set.mem_univ a
      obtain ⟨t, ht⟩ := TopologicalSpace.Opens.mem_iSup.mp hb
      change X t ∉ a.asHomogeneousIdeal at ht
      by_cases hti : t = i
      · simpa only [hti] using ht
      · have htj : t = j := onlyOther ⟨t, hti⟩
        exact (ht (by rwa [htj])).elim
    let a' : U.toScheme := ⟨a, haU⟩
    have heq : PrimeSpectrum.comap e.toRingHom (E.hom a' : PrimeSpectrum D) =
        PrimeSpectrum.comap e.toRingHom (E.hom x : PrimeSpectrum D) := by
      apply PrimeSpectrum.ext
      exact (chart_eval_zero a' ha).trans (chart_eval_zero x hxj).symm
    have hax : a' = x := E.hom.homeomorph.injective
      (PrimeSpectrum.comap_injective_of_surjective e.toRingHom e.surjective heq)
    exact congrArg Subtype.val hax
  · rintro rfl
    exact hxj

/-- The projective line through a closed subsum point, with its pulled-back boundary. -/
public theorem subsum_line {k : Type} [Field k] [IsAlgClosed k] (n : ℕ) (hn : 2 ≤ n)
    (x : Proj (homogeneousSubmodule (Fin n) k)) (hx : IsClosed {x})
    (hB : x ∈ subsumLocus k n) (hD : x ∉ coordinateBoundary k n) :
    ∃ f : Proj (homogeneousSubmodule (Fin 2) k) ⟶ Proj (homogeneousSubmodule (Fin n) k),
      IsClosedImmersion f ∧ f ≫ projection k n = projection k 2 ∧ x ∈ Set.range f ∧
      f ⁻¹' coordinateBoundary k n =
        ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin 2) k) {X (0 : Fin 2)} ∪
        ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin 2) k) {X (1 : Fin 2)} := by
  let A := homogeneousSubmodule (Fin n) k
  let x₀ : ProjectiveSpectrum A := x
  have hD' : ¬ (∏ j, zeroSumCoord k n j) ∈ x₀.asHomogeneousIdeal := fun h ↦ hD
    ((ProjectiveSpectrum.mem_zeroLocus A x₀ _).mpr (Set.singleton_subset_iff.mpr h))
  have hxcoord (j : Fin (n + 1)) : zeroSumCoord k n j ∉ x₀.asHomogeneousIdeal := by
    intro h
    let : x₀.asHomogeneousIdeal.toIdeal.IsPrime := x₀.isPrime
    exact hD' (Ideal.IsPrime.prod_mem_iff.mpr ⟨j, Finset.mem_univ _, h⟩)
  let a : Fin n := ⟨0, by omega⟩
  have ha : x ∈ Proj.basicOpen A (X a) := hxcoord a.succ
  obtain ⟨v, _, hv⟩ := normalized_coordinates a x hx ha
  let p : Fin (n + 1) → k := fun j ↦ eval v (zeroSumCoord k n j)
  have hp (j : Fin (n + 1)) : p j ≠ 0 := fun h ↦
    hxcoord j ((hv 1 _ (zeroSumCoord_homogeneous k n j)).mpr h)
  have hsuc (j : Fin n) : p j.succ = v j := eval_X j
  have htot : ∑ j, p j = 0 := by
    change ∑ j, eval v (zeroSumCoord k n j) = 0
    rw [← map_sum, Fin.sum_univ_succ]
    change eval v (-(∑ j : Fin n, X j) + ∑ j : Fin n, X j) = 0
    rw [neg_add_cancel, map_zero]
  obtain ⟨I, hI, hlt, hm⟩ := hB
  have hIc : 2 ≤ Iᶜ.card := by
    have eq := Finset.card_add_card_compl I
    rw [Fintype.card_fin] at eq
    omega
  have hs : ∑ j ∈ I, p j = 0 := by
    change ∑ j ∈ I, eval v (zeroSumCoord k n j) = 0
    rw [← map_sum]
    refine (hv 1 _ ?_).mp ((ProjectiveSpectrum.mem_zeroLocus A x₀ _).mp hm (Set.mem_singleton _))
    change (∑ j ∈ I, zeroSumCoord k n j) ∈ A 1
    exact Submodule.sum_mem (A 1) (fun j _ ↦ zeroSumCoord_homogeneous k n j)
  have ht : ∑ j ∈ Iᶜ, p j = 0 := by simpa only [hs, zero_add, htot] using I.sum_add_sum_compl p
  refine ⟨blockLine I p hp hI hIc, blockLine_closedImmersion I p hp hI hIc,
    blockLine_projection I p hp hI hIc, blockLine_contains I p hp hI hIc x ?_,
    blockLine_boundary I p hp hI hIc hs ht⟩
  have heq : (fun j : Fin n ↦ p j.succ) = v := funext hsuc
  intro d g hg
  simpa only [heq] using hv d g hg

private theorem endpoint_marking (k : Type) [Field k] :
    let S := Proj (homogeneousSubmodule (Fin 2) k)
    ∃ D : Finset S, D.card = 2 ∧ (∀ x ∈ D, IsClosed {x}) ∧
      (D : Set S) =
        ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin 2) k) {X (0 : Fin 2)} ∪
        ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin 2) k) {X (1 : Fin 2)} := by
  classical
  intro S
  let A := homogeneousSubmodule (Fin 2) k
  obtain ⟨x, hx⟩ := endpoint_singleton k (1 : Fin 2) 0 (by decide)
  obtain ⟨y, hy⟩ := endpoint_singleton k (0 : Fin 2) 1 (by decide)
  have hx0 : X (0 : Fin 2) ∈ (show ProjectiveSpectrum A from x.val).asHomogeneousIdeal := by
    have h : x.val ∈ ProjectiveSpectrum.zeroLocus A {X (0 : Fin 2)} := hx.symm ▸ rfl
    exact (ProjectiveSpectrum.mem_zeroLocus A x.val _).mp h (Set.mem_singleton _)
  have hxy : x.val ≠ y.val := fun h ↦ y.property (h ▸ hx0)
  refine ⟨{x.val, y.val}, ?_, ?_, ?_⟩
  · simp [hxy]
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx ▸ ProjectiveSpectrum.isClosed_zeroLocus A _
    · exact hy ▸ ProjectiveSpectrum.isClosed_zeroLocus A _
  · rw [hx, hy, Finset.coe_insert, Finset.coe_singleton]
    exact Set.singleton_union.symm

private theorem marked_line_identity_not_big (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (D : Finset (Proj (homogeneousSubmodule (Fin 2) k))) (hD : ∀ x ∈ D, IsClosed {x})
    (hcard : D.card = 2) :
    let X := Proj (homogeneousSubmodule (Fin 2) k)
    ¬ Vojta.Big ((𝟙 X) ≫ projection k 2) (Vojta.logK (projection k 2) (D : Set X) (𝟙 X)) := by
  intro X
  obtain ⟨_, hdeg, p, hp, H, hH⟩ := marked_line_resolution k
  have hpos : 0 < Vojta.degree H := by rw [hdeg p hp H hH]; decide
  have ht := (line_test k D hD H hH.1 hpos).1
  have he : ⇑(𝟙 X : X ⟶ X) ⁻¹' (D : Set X) = (D : Set X) := rfl
  rw [Vojta.logK, Category.id_comp, he, ht, hcard]
  decide

/-- The exceptional line obtained by scaling a subsum block and its complement contains
the given geometric closed point. -/
public theorem subsum_ruling {k : Type} [Field k]
    [IsAlgClosed k] [CharZero k] (n : ℕ) (hn : 2 ≤ n) (p : Proj (homogeneousSubmodule (Fin n) k))
    (hp : IsClosed {p}) (hB : p ∈ subsumLocus k n) (hD : p ∉ coordinateBoundary k n) :
    p ∈ Vojta.exceptionalUnion (projection k n) (coordinateBoundary k n) := by
  obtain ⟨f, hf, hbase, hp', hboundary⟩ := subsum_line n hn p hp hB hD
  obtain ⟨D, hcard, hclosed, he⟩ := endpoint_marking k
  have hD' : f ⁻¹' coordinateBoundary k n ≠ Set.univ := by
    obtain ⟨x, rfl⟩ := hp'
    exact fun h ↦ hD (show x ∈ f ⁻¹' coordinateBoundary k n from h.symm ▸ Set.mem_univ x)
  refine Or.inr ⟨_, f, ⟨projectiveLine_integral k, hf, ?_⟩, hD', ?_, hp'⟩
  · rw [projectiveLine_dim k]
    decide
  · rw [hbase, hboundary, ← he]
    have hclosed' : IsClosed (D : Set (Proj (homogeneousSubmodule (Fin 2) k))) := by
      rw [show (D : Set _) = ⋃ x ∈ D, ({x} : Set _) by ext x; simp]
      exact D.finite_toSet.isClosed_biUnion hclosed
    have : IsProper (projection k 2) := projection_isProper k 2
    have hresolution := (Vojta.Comparison.resolution_iff hclosed').mp
      ((marked_line_resolution k).1 D hclosed)
    rw [Vojta.Comparison.generalType_iff _ hclosed',
      Vojta.Geometry.canonicalSpec.logGeneral_iff hresolution,
      ← Vojta.Comparison.res_big_iff hclosed' hresolution]
    exact marked_line_identity_not_big k D hclosed hcard

end AbcDConjecture.Threshold
