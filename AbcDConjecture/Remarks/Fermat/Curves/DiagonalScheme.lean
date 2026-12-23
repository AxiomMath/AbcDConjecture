/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.ChartDefs
public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import AbcDConjecture.Geometry.Plane.Surface
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases

/-! # The closed projective lines of a signed Fermat surface -/

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

namespace AbcDConjecture.Remarks.Fermat

open Plane

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A partition into two ordered pairs, with a cancelling ratio for each pair. -/
public structure DiagonalData {K : Type} [Field K] (n : ℕ) (a : Fin 4 → Kˣ) where
  /-- The two pairs have indices `p 0, p 1` and `p 2, p 3`. -/
  p : Equiv.Perm (Fin 4)
  /-- The ratio `X (p 0) / X (p 1)`. -/
  c : K
  /-- The ratio `X (p 2) / X (p 3)`. -/
  d : K
  /-- The first pair cancels on the line. -/
  hc : (a (p 0) : K) * c ^ n + (a (p 1) : K) = 0
  /-- The second pair cancels on the line. -/
  hd : (a (p 2) : K) * d ^ n + (a (p 3) : K) = 0

section ProjSurjection

variable {A B σ τ : Type} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f)

include hf in
private theorem homogeneous_preimage {d : ℕ} {b : B} (hb : b ∈ ℬ d) :
    ∃ a ∈ 𝒜 d, f a = b := by
  obtain ⟨a, rfl⟩ := hf b
  refine ⟨DirectSum.decompose 𝒜 a d, SetLike.coe_mem _, ?_⟩
  rw [f.map_directSumDecompose, DirectSum.decompose_of_mem_same ℬ hb]

include hf in
private theorem irrelevant_le_map :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f := by
  change (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).toIdeal
  rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.toIdeal_irrelevant_le]
  intro d hd b hb
  obtain ⟨a, ha, rfl⟩ := homogeneous_preimage f hf hb
  exact Ideal.mem_map_of_mem f.toRingHom (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd ha)

private theorem projMap_closedImmersion :
    IsClosedImmersion (Proj.map f (irrelevant_le_map f hf)) := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
    (Proj.affineOpenCover 𝒜).openCover
  intro j
  let i : (d : ℕ+) × 𝒜 d.val := j
  let s : A := i.2.val
  have hs : s ∈ 𝒜 i.1.val := i.2.property
  have hd : 0 < i.1.val := i.1.property
  let h := irrelevant_le_map f hf
  let g := Spec.map (CommRingCat.ofHom (Away.map f s))
  have hpb := IsOpenImmersion.isPullback g (Proj.awayι ℬ (f s) (f.map_mem hs) hd)
    (Proj.awayι 𝒜 s hs hd) (Proj.map f h) (Proj.awayι_comp_map f h hd s hs) (by
      rw [Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.map_preimage_basicOpen])
  have hg : IsClosedImmersion g := by
    apply IsClosedImmersion.spec_of_surjective
    intro z
    obtain ⟨m, b, hb, rfl⟩ := Away.mk_surjective ℬ (f.map_mem hs) z
    obtain ⟨a, ha, rfl⟩ := homogeneous_preimage f hf hb
    exact ⟨Away.mk 𝒜 hs m a ha, Away.map_mk f s hs m a ha⟩
  change IsClosedImmersion (Limits.pullback.snd (Proj.map f h) (Proj.awayι 𝒜 s hs hd))
  rw [← hpb.flip.isoPullback_inv_snd]
  infer_instance

private theorem mem_range_projMap (x : Proj 𝒜) :
    x ∈ Set.range (Proj.map f (irrelevant_le_map f hf)) ↔
      RingHom.ker f.toRingHom ≤ x.asHomogeneousIdeal.toIdeal := by
  change ProjectiveSpectrum 𝒜 at x
  let h := irrelevant_le_map f hf
  change (∃ y : ProjectiveSpectrum ℬ, ProjectiveSpectrum.comapFun f h y = x) ↔ _
  constructor
  · rintro ⟨y, rfl⟩ z hz
    change f z ∈ y.asHomogeneousIdeal.toIdeal
    change f z = 0 at hz
    rw [hz]
    exact y.asHomogeneousIdeal.toIdeal.zero_mem
  · intro hker
    let I := x.asHomogeneousIdeal.map f
    have hcomap : I.comap f = x.asHomogeneousIdeal := by
      apply HomogeneousIdeal.toIdeal_injective
      change (x.asHomogeneousIdeal.toIdeal.map f.toRingHom).comap f.toRingHom = _
      exact (Ideal.comap_map_of_surjective' f.toRingHom hf _).trans (sup_eq_left.mpr hker)
    let : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    have hprime : I.toIdeal.IsPrime := Ideal.map_isPrime_of_surjective hf hker
    have hirr : ¬ HomogeneousIdeal.irrelevant ℬ ≤ I := by
      intro hi
      apply x.not_irrelevant_le
      rw [← hcomap]
      change (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ _
      rw [HomogeneousIdeal.toIdeal_irrelevant_le]
      intro d hd z hz
      exact hi (HomogeneousIdeal.mem_irrelevant_of_mem _ hd (f.map_mem hz))
    exact ⟨⟨I, hprime, hirr⟩, ProjectiveSpectrum.ext hcomap⟩

end ProjSurjection

variable {K : Type} [Field K] {n : ℕ} {a : Fin 4 → Kˣ}

local notation "S" => MvPolynomial (Fin 4) K
local notation "T" => MvPolynomial (Fin 2) K
local notation "B" => homogeneousSubmodule (Fin 2) K

/-- The linear equation that imposes a prescribed ratio of two coordinates. -/
@[expose] public def diagonalEquation (r s : Fin 4) (c : K) : S := X r - C c * X s

/-- Ratio equations are homogeneous linear forms. -/
public theorem diagonalEquation_homogeneous (r s : Fin 4) (c : K) :
    (diagonalEquation r s c).IsHomogeneous 1 :=
  (isHomogeneous_X K r).sub (isHomogeneous_C_mul_X c s)

variable (D : DiagonalData n a)

private def form (j : Fin 4) : T := ![C D.c * X 0, X 0, C D.d * X 1, X 1] (D.p.symm j)

@[simp] private theorem form_perm (j : Fin 4) :
    form D (D.p j) = ![C D.c * X 0, X 0, C D.d * X 1, X 1] j := by simp [form]

private def ambientMap : projectiveGrading K →+*ᵍ B where
  toRingHom := eval₂Hom C (form D)
  map_mem {d z} hz := by
    change (eval₂ C (form D) z).IsHomogeneous d
    have hform (j : Fin 4) : (form D j).IsHomogeneous 1 := by
      obtain ⟨j, rfl⟩ := D.p.surjective j
      rw [form_perm]
      fin_cases j
      · exact isHomogeneous_C_mul_X _ _
      · exact isHomogeneous_X _ _
      · exact isHomogeneous_C_mul_X _ _
      · exact isHomogeneous_X _ _
    simpa only [one_mul] using
      (show z.IsHomogeneous d from hz).eval₂ C (form D) (isHomogeneous_C _) hform

@[simp] private theorem ambientMap_C (b : K) : ambientMap D (C b) = C b := eval₂_C _ _ _

@[simp] private theorem ambientMap_X (j : Fin 4) : ambientMap D (X j) = form D j := eval₂_X _ _ _

private def sectionMap : T →+* S := eval₂Hom C ![X (D.p 1), X (D.p 3)]

private theorem ambientMap_sectionMap (z : T) : ambientMap D (sectionMap D z) = z := by
  change ((ambientMap D).toRingHom.comp (sectionMap D)) z = (RingHom.id T) z
  apply MvPolynomial.hom_eq_hom
  · ext b
    simp [sectionMap]
  · intro j
    fin_cases j <;> simp [sectionMap]

private theorem ambientMap_surjective : Function.Surjective (ambientMap D) :=
  fun z ↦ ⟨sectionMap D z, ambientMap_sectionMap D z⟩

private theorem ambientMap_signedPolynomial : ambientMap D (signedPolynomial n a) = 0 := by
  have hpair (b e : K) (u : K) (i : Fin 2) (h : b * u ^ n + e = 0) :
      C b * (C u * X i : T) ^ n + C e * X i ^ n = 0 := by
    rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul, ← add_mul, ← map_add, h, map_zero,
      zero_mul]
  rw [signedPolynomial, map_sum,
    ← Equiv.sum_comp D.p (fun j ↦ ambientMap D (C (a j : K) * X j ^ n))]
  simp only [Fin.sum_univ_four, map_mul, map_pow, ambientMap_C, ambientMap_X, form_perm]
  change C (a (D.p 0) : K) * (C D.c * X 0) ^ n + C (a (D.p 1) : K) * X 0 ^ n +
    C (a (D.p 2) : K) * (C D.d * X 1) ^ n + C (a (D.p 3) : K) * X 1 ^ n = 0
  rw [hpair _ _ _ _ D.hc, zero_add, hpair _ _ _ _ D.hd]

private def lineMap : signedSurfaceGrading n a →+*ᵍ B where
  toRingHom := Ideal.Quotient.lift _ (ambientMap D).toRingHom (by
    intro z hz
    exact (Ideal.span_le.mpr (fun _ h ↦ by
      obtain rfl := Set.mem_singleton_iff.mp h
      exact ambientMap_signedPolynomial D) :
      signedSurfaceIdeal n a ≤ RingHom.ker (ambientMap D).toRingHom) hz)
  map_mem := by
    rintro j _ ⟨x, hx, rfl⟩
    exact (ambientMap D).map_mem hx

private theorem lineMap_surjective : Function.Surjective (lineMap D) := by
  intro z
  obtain ⟨w, rfl⟩ := ambientMap_surjective D z
  exact ⟨signedSurfaceQuotient n a w, rfl⟩

/-- The closed embedding `[u:v] ↦ [c*u:u:d*v:v]` in the coordinates ordered by `D.p`. -/
public def diagonalLine : Proj B ⟶ signedSurface n a :=
  Proj.map (lineMap D) (irrelevant_le_map _ (lineMap_surjective D))

public instance : IsClosedImmersion (diagonalLine D) :=
  projMap_closedImmersion _ (lineMap_surjective D)

private theorem diagonalLine_ambient : diagonalLine D ≫ signedSurfaceι n a =
    Proj.map (ambientMap D) (irrelevant_le_map _ (ambientMap_surjective D)) := by
  exact (Proj.map_comp (signedSurfaceQuotient n a) (lineMap D)
    (signedSurface_irrelevant_le_map n a) (irrelevant_le_map _ (lineMap_surjective D))).symm

private def diagonalIdeal : Ideal S :=
  Ideal.span {diagonalEquation (D.p 0) (D.p 1) D.c, diagonalEquation (D.p 2) (D.p 3) D.d}

private theorem ker_ambientMap : RingHom.ker (ambientMap D).toRingHom = diagonalIdeal D := by
  apply le_antisymm
  · let q : S →+* S ⧸ diagonalIdeal D := Ideal.Quotient.mk _
    have h0 : q (X (D.p 0)) = q (C D.c * X (D.p 1)) := by
      apply sub_eq_zero.mp
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have h2 : q (X (D.p 2)) = q (C D.d * X (D.p 3)) := by
      apply sub_eq_zero.mp
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have heq (z : S) : q (sectionMap D (ambientMap D z)) = q z := by
      change ((q.comp (sectionMap D)).comp (ambientMap D).toRingHom) z = q z
      apply MvPolynomial.hom_eq_hom
      · ext b
        simp [sectionMap]
      · intro j
        obtain ⟨j, rfl⟩ := D.p.surjective j
        fin_cases j
        · simpa [sectionMap] using h0.symm
        · simp [sectionMap]
        · simpa [sectionMap] using h2.symm
        · simp [sectionMap]
    intro z hz
    change ambientMap D z = 0 at hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← heq, hz, map_zero, map_zero]
  · rw [diagonalIdeal, Ideal.span_le]
    intro z hz
    rcases hz with hz | hz
    · change ambientMap D z = 0
      simp [hz, diagonalEquation]
    · rw [Set.mem_singleton_iff] at hz
      change ambientMap D z = 0
      simp [hz, diagonalEquation]

/-- A point of the surface lies on a diagonal line exactly when it satisfies its two
linear equations. This also tests nonclosed scheme points, including generic points. -/
public theorem mem_range_diagonalLine (x : signedSurface n a) :
    x ∈ Set.range (diagonalLine D) ↔
      x ∈ surfaceZeroLocus n a (diagonalEquation (D.p 0) (D.p 1) D.c) ∧
      x ∈ surfaceZeroLocus n a (diagonalEquation (D.p 2) (D.p 3) D.d) := by
  have hinj := (IsClosedImmersion.isClosedEmbedding (signedSurfaceι n a)).injective
  have hr : x ∈ Set.range (diagonalLine D) ↔
      signedSurfaceι n a x ∈ Set.range (diagonalLine D ≫ signedSurfaceι n a) := by
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, hinj hy⟩
  rw [hr]
  have he := diagonalLine_ambient D
  change diagonalLine D ≫ signedSurfaceι n a = (Proj.map (ambientMap D)
    (irrelevant_le_map _ (ambientMap_surjective D)) : Proj B ⟶ projectiveSpace K) at he
  rw [he]
  let z : Proj (projectiveGrading K) := signedSurfaceι n a x
  change z ∈ Set.range (Proj.map (ambientMap D) (irrelevant_le_map _ (ambientMap_surjective D))) ↔ _
  rw [mem_range_projMap _ (ambientMap_surjective D), ker_ambientMap, diagonalIdeal, Ideal.span_le]
  change _ ↔ {diagonalEquation (D.p 0) (D.p 1) D.c} ⊆ (z.asHomogeneousIdeal : Set S) ∧
    {diagonalEquation (D.p 2) (D.p 3) D.d} ⊆ (z.asHomogeneousIdeal : Set S)
  simp only [Set.singleton_subset_iff, Set.insert_subset_iff]
  rfl

end

end AbcDConjecture.Remarks.Fermat
