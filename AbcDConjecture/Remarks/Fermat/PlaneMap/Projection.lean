/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Surface
public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Remarks.Fermat.PlaneMap.Projection.Graded
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
public import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import Mathlib.AlgebraicGeometry.Morphisms.AffineAnd
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.RingHom.Finite

/-! # Projection from a coordinate vertex of a signed Fermat surface

The positive-degree diagonal equation excludes each coordinate vertex. Thus the three
retained standard charts define the coordinate projection everywhere on the surface.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization MvPolynomial
open scoped BigOperators

noncomputable section

namespace AbcDConjecture.Remarks.Fermat

open Plane

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "planeGrade" => homogeneousSubmodule (Fin 3)

variable {K : Type u} [Field K] (n : ℕ) (a : Fin 4 → Kˣ) (j : Fin 4)

/-- The graded pullback on homogeneous coordinate rings: each variable is sent to its
retained coordinate, indexed by `j.succAbove`. -/
@[expose] def coordinateProjectionGraded : planeGrade K →+*ᵍ signedSurfaceGrading n a :=
  (signedSurfaceQuotient n a).comp
    { toRingHom := (rename j.succAbove).toRingHom
      map_mem := fun h ↦ IsHomogeneous.rename_isHomogeneous h }

@[simp] theorem coordinateProjectionGraded_apply (p : MvPolynomial (Fin 3) K) :
    coordinateProjectionGraded n a j p = signedSurfaceQuotient n a (rename j.succAbove p) := rfl

@[simp] theorem coordinateProjectionGraded_X (i : Fin 3) :
    coordinateProjectionGraded n a j (X i) = signedSurfaceQuotient n a (X (j.succAbove i)) := by
  rw [coordinateProjectionGraded_apply, rename_X]

@[simp] theorem coordinateProjectionGraded_C (c : K) :
    coordinateProjectionGraded n a j (C c) = signedSurfaceQuotient n a (C c) := by
  rw [coordinateProjectionGraded_apply, rename_C]

private theorem surfaceCoordinates_generate :
    Algebra.adjoin (signedSurfaceGrading n a 0)
      (Set.range fun i : Fin 4 ↦ signedSurfaceQuotient n a (X i)) = ⊤ := by
  let A := signedSurfaceGrading n a
  let q := signedSurfaceQuotient n a
  apply top_le_iff.mp
  intro z hz
  clear hz
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  change q p ∈ Algebra.adjoin (A 0) (Set.range (fun i : Fin 4 ↦ q (X i)))
  induction p using MvPolynomial.induction_on with
  | C b =>
    let c : A 0 := ⟨q (C b), q.map_mem (isHomogeneous_C _ b)⟩
    exact Subalgebra.algebraMap_mem _ c
  | add p q' hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

private theorem surfaceCoordinateCharts_cover :
    ⨆ i : Fin 4,
      Proj.basicOpen (signedSurfaceGrading n a) (signedSurfaceQuotient n a (X i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ _
    (fun i ↦ ⟨1, (signedSurfaceQuotient n a).map_mem (isHomogeneous_X K i)⟩)
    (surfaceCoordinates_generate n a)

/-- Every point of the signed surface belongs to one of the three retained charts. -/
theorem coordinateProjectionCharts_cover (hn : 0 < n) :
    ⨆ i : Fin 3, Proj.basicOpen (signedSurfaceGrading n a)
      (coordinateProjectionGraded n a j (X i)) = ⊤ := by
  classical
  let A := signedSurfaceGrading n a
  let q := signedSurfaceQuotient n a
  apply top_le_iff.mp
  intro z _
  let p : ProjectiveSpectrum A := z
  let I := p.asHomogeneousIdeal.toIdeal
  let : I.IsPrime := p.isPrime
  apply TopologicalSpace.Opens.mem_iSup.mpr
  by_contra! h
  have hmem (i : Fin 3) : q (X (j.succAbove i)) ∈ I := by
    have hi := h i
    rw [coordinateProjectionGraded_X, Proj.mem_basicOpen, not_not] at hi
    exact hi
  let v : Fin 4 → signedSurfaceRing n a := fun i ↦ q (C (a i : K) * X i ^ n)
  have hv : v j + ∑ i : Fin 3, v (j.succAbove i) = 0 := by
    rw [← Fin.sum_univ_succAbove v j]
    change (∑ i, q (C (a i : K) * X i ^ n)) = 0
    rw [← map_sum]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (signedPolynomial n a))
  have hsum : (∑ i : Fin 3, v (j.succAbove i)) ∈ I := by
    apply Ideal.sum_mem
    intro i _
    change q (C (a (j.succAbove i) : K) * X (j.succAbove i) ^ n) ∈ I
    rw [map_mul, map_pow]
    exact I.mul_mem_left _ (I.pow_mem_of_mem (hmem i) n hn)
  have hj : v j ∈ I := by
    have h0 : v j + ∑ i : Fin 3, v (j.succAbove i) ∈ I := hv ▸ I.zero_mem
    simpa only [add_sub_cancel_right] using I.sub_mem h0 hsum
  have hu : IsUnit (q (C (a j : K))) :=
    ((a j).isUnit.map (C : K →+* MvPolynomial (Fin 4) K)).map q.toRingHom
  change q (C (a j : K) * X j ^ n) ∈ I at hj
  rw [map_mul, map_pow] at hj
  have hcoord : q (X j) ∈ I :=
    (p.isPrime.pow_mem_iff_mem n hn).mp
      ((p.isPrime.mem_or_mem hj).resolve_left (I.notMem_of_isUnit hu))
  have hfull := TopologicalSpace.Opens.mem_iSup.mp
    ((surfaceCoordinateCharts_cover n a).ge (Set.mem_univ z))
  obtain ⟨i, hi⟩ := hfull
  have hnot : q (X i) ∉ I := hi
  exact hnot ((Fin.forall_iff_succAbove (P := fun i ↦ q (X i) ∈ I) j).2 ⟨hcoord, hmem⟩ i)

/-- Drop coordinate `j` from the signed Fermat surface. The equation excludes the vertex
where only that coordinate is nonzero, so this is defined on the entire surface. -/
def coordinateProjection (hn : 0 < n) : signedSurface n a ⟶ Proj (planeGrade K) :=
  gradedMapOfCover (coordinateProjectionGraded n a j) X (isHomogeneous_X K) (fun _ ↦ Nat.one_pos)
    (coordinateProjectionCharts_cover n a j hn)

/-- On a retained chart the projection is `Spec` of the induced graded-localization map. -/
@[reassoc] theorem awayι_comp_coordinateProjection (hn : 0 < n) (i : Fin 3) :
    Proj.awayι (signedSurfaceGrading n a) (coordinateProjectionGraded n a j (X i))
        ((coordinateProjectionGraded n a j).map_mem (isHomogeneous_X K i)) Nat.one_pos ≫
      coordinateProjection n a j hn =
    Spec.map (CommRingCat.ofHom (Away.map (coordinateProjectionGraded n a j) (X i))) ≫
      Proj.awayι (planeGrade K) (X i) (isHomogeneous_X K i) Nat.one_pos :=
  awayι_comp_gradedMapOfCover _ _ _ _ _ i

/-- Projection sends a projective prime to its contraction along the coordinate inclusion
followed by the surface quotient. This holds also at nonclosed points. -/
theorem coordinateProjection_asHomogeneousIdeal (hn : 0 < n) (x : signedSurface n a) :
    (show ProjectiveSpectrum (planeGrade K) from
      coordinateProjection n a j hn x).asHomogeneousIdeal =
        HomogeneousIdeal.comap (coordinateProjectionGraded n a j)
          (show ProjectiveSpectrum (signedSurfaceGrading n a) from x).asHomogeneousIdeal :=
  gradedMapOfCover_asHomogeneousIdeal _ _ _ _ x

/-- Pulling back a standard open is the standard open of the pulled-back equation. -/
@[simp] theorem coordinateProjection_preimage_basicOpen (hn : 0 < n)
    (p : MvPolynomial (Fin 3) K) :
    coordinateProjection n a j hn ⁻¹ᵁ Proj.basicOpen (planeGrade K) p =
      Proj.basicOpen (signedSurfaceGrading n a) (coordinateProjectionGraded n a j p) := by
  ext x
  change ¬ p ∈ (show ProjectiveSpectrum (planeGrade K) from
    coordinateProjection n a j hn x).asHomogeneousIdeal ↔
      ¬ coordinateProjectionGraded n a j p ∈
        (show ProjectiveSpectrum (signedSurfaceGrading n a) from x).asHomogeneousIdeal
  rw [coordinateProjection_asHomogeneousIdeal]
  rfl

/-- The coordinate projection is a morphism over the base field. -/
@[reassoc] theorem coordinateProjection_comp_toSpec {K : Type} [Field K]
    (n : ℕ) (a : Fin 4 → Kˣ) (j : Fin 4) (hn : 0 < n) :
    coordinateProjection n a j hn ≫ Threshold.projection K 3 = signedSurfaceToSpec n a := by
  let f := coordinateProjectionGraded n a j
  let A := projectiveGrading K
  let B := signedSurfaceGrading n a
  let q := signedSurfaceQuotient n a
  let U := gradedImageCover f X (isHomogeneous_X K) (fun _ ↦ Nat.one_pos)
    (coordinateProjectionCharts_cover n a j hn)
  apply U.hom_ext
  intro i
  let i' : Fin 3 := i
  let p := rename j.succAbove (X i' : MvPolynomial (Fin 3) K)
  have hXi : X i' ∈ planeGrade K 1 := isHomogeneous_X K i'
  have hp : p ∈ A 1 := (isHomogeneous_X K i').rename_isHomogeneous
  change Proj.awayι B (f (X i')) (f.map_mem hXi) Nat.one_pos ≫
      coordinateProjection n a j hn ≫ Threshold.projection K 3 =
    Proj.awayι B (q p) (q.map_mem hp) Nat.one_pos ≫ signedSurfaceToSpec n a
  erw [awayι_comp_coordinateProjection_assoc n a j hn i' (Threshold.projection K 3)]
  rw [signedSurfaceToSpec, signedSurfaceι]
  erw [Proj.awayι_comp_map_assoc q (signedSurface_irrelevant_le_map n a) Nat.one_pos p hp
    (projectiveSpaceToSpec K)]
  rw [Threshold.projection, projectiveSpaceToSpec]
  erw [Proj.awayι_toSpecZero_assoc (planeGrade K) (X i') hXi Nat.one_pos,
    Proj.awayι_toSpecZero_assoc A p hp Nat.one_pos]
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun g : K →+* Away B (f (X i')) ↦ Spec.map (CommRingCat.ofHom g))
  apply RingHom.ext
  intro b
  apply HomogeneousLocalization.val_injective
  change Localization.mk (f (C b)) _ = Localization.mk (q (C b)) _
  rw [coordinateProjectionGraded_C]
  congr 1
  exact Subtype.ext ((map_one f).trans (map_one q).symm)

section ChartFiniteness

variable (i : Fin 3)

local notation "A" => planeGrade K
local notation "B" => signedSurfaceGrading n a
local notation "Q" => signedSurfaceRing n a
local notation "f" => coordinateProjectionGraded n a j
local notation "q" => signedSurfaceQuotient n a
local notation "s" => (X i : MvPolynomial (Fin 3) K)
local notation "t" => f s
local notation "D" => Away A s
local notation "H" => Away B t
local notation "L" => Localization.Away t

private def planeCoeff : K →+* D :=
  (fromZeroRingHom A (Submonoid.powers s)).comp (algebraMap K (A 0))

private theorem awayMap_planeCoeff (c : K) :
    Away.map f s (planeCoeff i c) =
      fromZeroRingHom B (Submonoid.powers t)
        ⟨q (C c), GradedRingHom.map_mem q (isHomogeneous_C _ _)⟩ := by
  apply val_injective
  change Localization.mk (f (C c)) _ = Localization.mk (q (C c)) _
  rw [coordinateProjectionGraded_C]
  congr 1
  exact Subtype.ext (map_one f)

private def retainedRatio (l : Fin 3) : D :=
  Away.mk A (isHomogeneous_X K i) 1 (X l) (by simpa using isHomogeneous_X K l)

private def surfaceRatio (l : Fin 4) : H :=
  Away.mk B (GradedRingHom.map_mem f (isHomogeneous_X K i)) 1 (q (X l))
    (by simpa using GradedRingHom.map_mem q (isHomogeneous_X K l))

private theorem awayMap_retainedRatio (l : Fin 3) :
    Away.map f s (retainedRatio i l) = surfaceRatio n a j i (j.succAbove l) := by
  unfold retainedRatio surfaceRatio
  erw [Away.map_mk f s (isHomogeneous_X K i)]
  congr 1
  exact coordinateProjectionGraded_X n a j l

/-- The omitted ratio is integral over the coordinate ring of a retained plane chart. -/
private theorem isIntegral_omittedRatio (hn : 0 < n) :
    letI := (Away.map f s).toAlgebra
    IsIntegral D (surfaceRatio n a j i j) := by
  let : Algebra D H := (Away.map f s).toAlgebra
  let c := planeCoeff (K := K) i
  let r := surfaceRatio n a j i
  let h := algebraMap D H
  let loc := algebraMap Q L
  have hcoeff (b : K) : (h (c b)).val = loc (q (C b)) := by
    change (Away.map f s (planeCoeff i b)).val = _
    rw [awayMap_planeCoeff n a j i b]
    change Localization.mk (q (C b)) 1 = _
    exact Localization.mk_one_eq_algebraMap _
  have hr (l : Fin 4) : (r l).val * loc t = loc (q (X l)) := by
    simpa only [r, surfaceRatio, Away.val_mk, pow_one, Localization.mk_eq_mk'] using
      (IsLocalization.mk'_spec L (q (X l)) (⟨t, Submonoid.mem_powers _⟩ : Submonoid.powers t))
  have hsum : ∑ l : Fin 4, h (c (a l : K)) * r l ^ n = 0 := by
    apply val_injective
    have hu : IsUnit (loc t) := IsLocalization.Away.algebraMap_isUnit t
    apply (hu.pow n).mul_left_inj.mp
    change algebraMap H L (∑ l : Fin 4, h (c (a l : K)) * r l ^ n) * loc t ^ n = _
    simp only [map_sum, map_mul, map_pow, HomogeneousLocalization.algebraMap_apply, hcoeff,
      Finset.sum_mul, mul_assoc, ← mul_pow, hr, val_zero, zero_mul]
    have hzero : q (signedPolynomial n a) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have hz := congrArg loc hzero
    simpa only [signedPolynomial, map_sum, map_mul, map_pow, map_zero] using hz
  let b : D := ∑ l : Fin 3, c (a (j.succAbove l) : K) * retainedRatio i l ^ n
  have hb : h b = ∑ l : Fin 3, h (c (a (j.succAbove l) : K)) * r (j.succAbove l) ^ n := by
    simp only [b, map_sum, map_mul, map_pow]
    exact Finset.sum_congr rfl fun l _ ↦ by
      change _ * Away.map f s (retainedRatio i l) ^ n = _
      rw [awayMap_retainedRatio]
  rw [Fin.sum_univ_succAbove _ j, ← hb] at hsum
  have hpow : r j ^ n = h (-(c (↑((a j)⁻¹) : K) * b)) := by
    have hone : h (c (↑((a j)⁻¹) : K)) * h (c (a j : K)) = 1 := by
      rw [← map_mul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, map_one]
    have he := congrArg (h (c (↑((a j)⁻¹) : K)) * ·) hsum
    rw [mul_add, ← mul_assoc, hone, one_mul, mul_zero] at he
    rw [map_neg, map_mul]
    exact eq_neg_of_add_eq_zero_left he
  apply IsIntegral.of_pow hn
  rw [hpow]
  exact isIntegral_algebraMap

/-- Each affine chart map is finite: the coordinate ring is generated by the omitted ratio,
which satisfies a monic equation of degree `n`. -/
theorem coordinateProjection_awayMap_finite (hn : 0 < n) : (Away.map f s).Finite := by
  let : Algebra D H := (Away.map f s).toAlgebra
  let r := surfaceRatio n a j i
  let T : Subalgebra D H := Algebra.adjoin D {r j}
  have hcoeff (c : B 0) : algebraMap (B 0) H c ∈ T := by
    obtain ⟨p, hp, he⟩ := c.property
    have hp' : p.IsHomogeneous 0 := hp
    have hp0 := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr hp')
    let b := p.coeff 0
    have hc : c = ⟨q (C b), GradedRingHom.map_mem q (isHomogeneous_C _ _)⟩ :=
      Subtype.ext (he.symm.trans (GradedRingHom.congr_arg q hp0))
    rw [hc]
    change fromZeroRingHom B (Submonoid.powers t) _ ∈ T
    rw [← awayMap_planeCoeff n a j i b]
    exact T.algebraMap_mem _
  have hr : ∀ l : Fin 4, r l ∈ T := by
    apply (Fin.forall_iff_succAbove (P := fun l ↦ r l ∈ T) j).2
    refine ⟨Algebra.self_mem_adjoin_singleton D (r j), fun l ↦ ?_⟩
    rw [show r (j.succAbove l) = _ from (awayMap_retainedRatio n a j i l).symm]
    exact T.algebraMap_mem _
  let T₀ : Subalgebra (B 0) H := { T.toSubsemiring with algebraMap_mem' := hcoeff }
  have hi : t ∈ B 1 := GradedRingHom.map_mem f (isHomogeneous_X K i)
  have hl (l : Fin 4) : q (X l) ∈ B 1 := GradedRingHom.map_mem q (isHomogeneous_X K l)
  have hgen := Away.adjoin_mk_prod_pow_eq_top hi (Fin 4)
    (fun l ↦ q (X l)) (surfaceCoordinates_generate n a) (fun _ ↦ 1) hl
  have hT₀ : T₀ = ⊤ := by
    refine top_le_iff.mp (hgen ▸ Algebra.adjoin_le ?_)
    rintro _ ⟨m, es, hes, _, rfl⟩
    have he : ∑ l, es l = m := by simpa [smul_eq_mul] using hes
    have heq : (Away.mk B hi m (∏ l, q (X l) ^ es l)
        (hes ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun l _ ↦ hl l) : H) =
        ∏ l, r l ^ es l := by
      apply (show Function.Injective (algebraMap H L) from val_injective _)
      simp only [map_prod, map_pow, HomogeneousLocalization.algebraMap_apply, r, surfaceRatio,
        Away.val_mk, Localization.mk_pow, Localization.mk_prod, pow_one]
      congr 1
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, Finset.prod_pow_eq_pow_sum, he]
    rw [heq]
    exact prod_mem (fun l _ ↦ pow_mem (hr l) _)
  have ht : T = ⊤ := top_le_iff.mp fun x _ ↦ show x ∈ T₀ from
    hT₀.symm ▸ (show x ∈ (⊤ : Subalgebra (B 0) H) by trivial)
  have hfin : Module.Finite D T :=
    Algebra.finite_adjoin_simple_of_isIntegral (isIntegral_omittedRatio n a j i hn)
  have : Module.Finite D (⊤ : Subalgebra D H) := ht ▸ hfin
  let e : (⊤ : Subalgebra D H) ≃ₐ[D] H := Subalgebra.topEquiv
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

/-- The inverse image of a retained plane chart is the corresponding surface chart,
and the square is Cartesian with the degree-zero localization map on top. -/
theorem coordinateProjection_isPullback_chart (hn : 0 < n) :
    IsPullback (Spec.map (CommRingCat.ofHom (Away.map f s)))
      (Proj.awayι B t (GradedRingHom.map_mem f (isHomogeneous_X K i)) Nat.one_pos)
      (Proj.awayι A s (isHomogeneous_X K i) Nat.one_pos) (coordinateProjection n a j hn) := by
  have hXi : s ∈ A 1 := isHomogeneous_X K i
  have ht : t ∈ B 1 := GradedRingHom.map_mem f hXi
  let u := Proj.awayι B t ht Nat.one_pos
  let v := Proj.awayι A s hXi Nat.one_pos
  let g := Spec.map (CommRingCat.ofHom (Away.map f s))
  change IsPullback g u v (coordinateProjection n a j hn)
  let : IsOpenImmersion u := Proj.instIsOpenImmersionAwayι B t ht Nat.one_pos
  let : IsOpenImmersion v := Proj.instIsOpenImmersionAwayι A s hXi Nat.one_pos
  refine IsOpenImmersion.isPullback g u v _ (awayι_comp_coordinateProjection n a j hn i) ?_
  change coordinateProjection n a j hn ⁻¹ᵁ v.opensRange = u.opensRange
  rw [show v.opensRange = Proj.basicOpen A s from Proj.opensRange_awayι A s hXi Nat.one_pos,
    show u.opensRange = Proj.basicOpen B t from Proj.opensRange_awayι B t ht Nat.one_pos]
  exact coordinateProjection_preimage_basicOpen n a j hn s

private theorem planeCoordinateCharts_cover :
    ⨆ l : Fin 3, Proj.basicOpen A (X l) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' A X (fun l ↦ ⟨1, isHomogeneous_X K l⟩) ?_
  apply top_le_iff.mp
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C b =>
    let c : A 0 := ⟨C b, isHomogeneous_C _ _⟩
    exact Subalgebra.algebraMap_mem _ c
  | add p₁ p₂ hp₁ hp₂ => exact add_mem hp₁ hp₂
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- The coordinate projection is finite, as witnessed by an integral affine chart map
on each of the three standard charts of the plane. -/
theorem coordinateProjection_isFinite (hn : 0 < n) :
    IsFinite (coordinateProjection n a j hn) := by
  let hcover : (⨆ l : Fin 3, Proj.basicOpen A (GradedRingHom.id A (X l))) = ⊤ :=
    planeCoordinateCharts_cover (K := K)
  let U := gradedImageCover (GradedRingHom.id A) X (isHomogeneous_X K)
    (fun _ ↦ Nat.one_pos) hcover
  have hAff : HasAffineProperty (@IsFinite.{u}) (affineAnd RingHom.Finite) := by
    erw [HasAffineProperty.affineAnd_iff _ RingHom.finite_respectsIso
      RingHom.finite_localizationPreserves.away RingHom.finite_ofLocalizationSpan]
    simp [isFinite_iff]
  let : IsZariskiLocalAtTarget (@IsFinite.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ hAff
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsFinite.{u}) U ?_
  intro l
  let l' : Fin 3 := l
  let v := Proj.awayι A (X l') (isHomogeneous_X K l') Nat.one_pos
  have h := coordinateProjection_isPullback_chart n a j l' hn
  let g := Spec.map (CommRingCat.ofHom (Away.map f (X l')))
  have hg : IsFinite g :=
    (IsFinite.SpecMap_iff _).mpr (coordinateProjection_awayMap_finite n a j l' hn)
  change IsFinite (pullback.snd (coordinateProjection n a j hn) v)
  erw [← h.flip.isoPullback_inv_snd]
  change IsFinite (h.flip.isoPullback.inv ≫ g)
  exact MorphismProperty.IsStableUnderComposition.comp_mem
    (P := @IsFinite.{u}) h.flip.isoPullback.inv g (inferInstanceAs (IsFinite _)) hg

end ChartFiniteness

end AbcDConjecture.Remarks.Fermat
