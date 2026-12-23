/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Coordinate
public import AbcDConjecture.Geometry.Hyperplane
public import AbcDConjecture.Geometry.Threshold.BinaryScaledProj
import AbcDConjecture.Geometry.Threshold.BinarySupport
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Geometry.Threshold.ProjCoefficientMap
public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Identities.PowerSumSpan
import all AbcDConjecture.Identities.PowerSumSpan
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # The polynomial parametrization from the binary relation

Substituting the signed forms induces a proper map from the projective line. The affine
chart maps fix the base field, and the pure powers and sum of the two parameters determine
the inverse image of the coordinate boundary.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace AbcDConjecture.Threshold.BinaryCurve

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

section BinaryForms

open scoped BigOperators
open HomogeneousLocalization

variable (K : Type) [Field K] [CharZero K]
variable (n : ℕ) (hn : 2 ≤ n) (γ : ℕ → ℤ)

local notation "A" => homogeneousSubmodule (Fin n) K
local notation "B" => homogeneousSubmodule (Fin 2) K
local notation "a" => (2 * n - 3)

private def bbIndex : Fin (n + 1) ≃ Fin 2 ⊕ Fin (n - 1) :=
  (finCongr (show n + 1 = 2 + (n - 1) by omega)).trans finSumFinEquiv.symm

private theorem bbIndex_zero : bbIndex n hn 0 = Sum.inl 0 := by
  apply finSumFinEquiv.injective
  simp only [bbIndex, Equiv.trans_apply, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
  exact Fin.ext rfl

private theorem bbIndex_one : bbIndex n hn 1 = Sum.inl 1 := by
  apply finSumFinEquiv.injective
  simp only [bbIndex, Equiv.trans_apply, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
  apply Fin.ext
  change 1 % (n + 1) = 1
  exact Nat.mod_eq_of_lt (by omega)

private theorem bbIndex_two : bbIndex n hn 2 = Sum.inr ⟨0, by omega⟩ := by
  apply finSumFinEquiv.injective
  simp only [bbIndex, Equiv.trans_apply, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
  apply Fin.ext
  have h : 2 < n + 1 := by omega
  change 2 % (n + 1) = 2 + 0
  rw [Nat.mod_eq_of_lt h, add_zero]

/-- The signed binary forms over `K`, indexed by the target coordinates. -/
public def bbForm (j : Fin (n + 1)) : MvPolynomial (Fin 2) K :=
  MvPolynomial.map (algebraMap ℚ K) (browkinBrzezinskiForms n γ (bbIndex n hn j))

/-- The first target coordinate is the power of the first parameter coordinate. -/
public theorem bbForm_zero : bbForm K n hn γ 0 = X 0 ^ a := by
  simp [bbForm, bbIndex_zero, browkinBrzezinskiForms]

/-- The second target coordinate is the power of the second parameter coordinate. -/
public theorem bbForm_one : bbForm K n hn γ 1 = X 1 ^ a := by
  simp [bbForm, bbIndex_one, browkinBrzezinskiForms]

/-- The third target coordinate is a scalar times the power of the coordinate sum. -/
public theorem bbForm_two : bbForm K n hn γ 2 = -((γ 0 : MvPolynomial (Fin 2) K) *
    (X 0 + X 1) ^ a) := by
  simp [bbForm, bbIndex_two, browkinBrzezinskiForms]

private theorem bbForm_homog (hγ : ∀ i ≤ n - 2, γ i ≠ 0) (j : Fin (n + 1)) :
    bbForm K n hn γ j ∈ B a :=
  ((binary_support.{0} n hn γ hγ).1 _).map _

/-- Substitute the binary forms for the surviving coordinates of the zero-sum model. -/
@[expose] public def bbSubst : MvPolynomial (Fin n) K →+* MvPolynomial (Fin 2) K :=
  eval₂Hom C (fun j => bbForm K n hn γ j.succ)

/-- Substitution multiplies homogeneous degrees by `2 * n - 3`. -/
public theorem bbSubst_homog (hγ : ∀ i ≤ n - 2, γ i ≠ 0)
    {d : ℕ} {x : MvPolynomial (Fin n) K} (hx : x ∈ A d) : bbSubst K n hn γ x ∈ B (a * d) := by
  rw [mem_homogeneousSubmodule] at hx ⊢
  change (eval₂ C (fun j => bbForm K n hn γ j.succ) x).IsHomogeneous (a * d)
  simpa only [Nat.mul_comm] using
    hx.eval₂ C (fun j => bbForm K n hn γ j.succ) (fun r => isHomogeneous_C _ r)
      (fun j => bbForm_homog K n hn γ hγ j.succ)

/-- Under the sum relation the substitution recovers the eliminated coordinate as well. -/
public theorem bbSubst_coord (hγsum : ∑ j, browkinBrzezinskiForms n γ j = 0)
    (j : Fin (n + 1)) : bbSubst K n hn γ (zeroSumCoord K n j) = bbForm K n hn γ j := by
  refine Fin.cases ?_ (fun i => eval₂Hom_X' _ _ i) j
  have hsum : ∑ j, bbForm K n hn γ j = 0 := by
    simp only [bbForm, ← map_sum, Equiv.sum_comp, hγsum, map_zero]
  rw [Fin.sum_univ_succ] at hsum
  change bbSubst K n hn γ (-∑ i : Fin n, X i) = _
  simp only [bbSubst, map_neg, map_sum, eval₂Hom_X']
  exact (eq_neg_of_add_eq_zero_left hsum).symm

/-- The two pure powers ensure there are no base points for the projective map. -/
public theorem bbSubst_cover (hγsum : ∑ j, browkinBrzezinskiForms n γ j = 0) :
    ScaledCover (𝒜 := A) (ℬ := B) (bbSubst K n hn γ) := by
  intro p
  have h : ∃ i : Fin 2, X i ∉ p.asHomogeneousIdeal := by
    by_contra! hl
    exact p.not_irrelevant_le (ProjCoefficientChange.irrelevant_le_span_X.trans
      (Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hl j)))
  obtain ⟨i, hi⟩ := h
  have hne : X i ^ a ∉ p.asHomogeneousIdeal :=
    fun hx => hi (p.isPrime.mem_of_pow_mem _ hx)
  by_cases he : i = 0
  · refine ⟨1, Nat.one_pos, zeroSumCoord K n 0, ?_, ?_⟩
    · change (-∑ j : Fin n, X j : MvPolynomial (Fin n) K).IsHomogeneous 1
      exact (IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_X K j).neg
    · rwa [bbSubst_coord K n hn γ hγsum, bbForm_zero, ← he]
  · have he' := Fin.eq_one_of_ne_zero i he
    let j : Fin n := ⟨0, by omega⟩
    refine ⟨1, Nat.one_pos, X j, isHomogeneous_X _ _, ?_⟩
    rw [bbSubst, eval₂Hom_X']
    have ht : j.succ = 1 := Fin.ext ((Nat.mod_eq_of_lt (by omega : 1 < n + 1)).symm)
    rwa [ht, bbForm_one, ← he']

/-- The projective parametrization given by the signed binary forms. -/
@[expose] public def bbMap (hγ : ∀ i ≤ n - 2, γ i ≠ 0)
    (hγsum : ∑ j, browkinBrzezinskiForms n γ j = 0) : Proj B ⟶ Proj A :=
  scaledProj (bbSubst K n hn γ) (bbSubst_homog K n hn γ hγ) (by omega)
    (bbSubst_cover K n hn γ hγsum)

variable {K n hn γ}
variable (hγ : ∀ i ≤ n - 2, γ i ≠ 0)
variable (hsum : ∑ j, browkinBrzezinskiForms n γ j = 0)

private theorem bbMap_preimage_zeroLocus (x : MvPolynomial (Fin n) K) :
    bbMap K n hn γ hγ hsum ⁻¹' ProjectiveSpectrum.zeroLocus A {x} =
      ProjectiveSpectrum.zeroLocus B {bbSubst K n hn γ x} := by
  ext p
  change (bbMap K n hn γ hγ hsum p : ProjectiveSpectrum A) ∈
    ProjectiveSpectrum.zeroLocus A {x} ↔ (p : ProjectiveSpectrum B) ∈ _
  change ({x} : Set (MvPolynomial (Fin n) K)) ⊆
      (bbMap K n hn γ hγ hsum p : ProjectiveSpectrum A).asHomogeneousIdeal ↔
    ({bbSubst K n hn γ x} : Set (MvPolynomial (Fin 2) K)) ⊆
      (p : ProjectiveSpectrum B).asHomogeneousIdeal
  rw [Set.singleton_subset_iff, Set.singleton_subset_iff]
  rfl

omit [CharZero K] in
private theorem projection_on_chart {m d : ℕ} {s : MvPolynomial (Fin m) K}
    (hs : s ∈ homogeneousSubmodule (Fin m) K d) (hd : 0 < d) :
    let G := homogeneousSubmodule (Fin m) K
    Proj.awayι G s hs hd ≫ projection K m =
      Spec.map (CommRingCat.ofHom
        ((fromZeroRingHom G (Submonoid.powers s)).comp (algebraMap K (G 0)))) := by
  simp only [projection, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- The binary parametrization commutes with the structure morphisms to `Spec K`. -/
public theorem bbMap_over : bbMap K n hn γ hγ hsum ≫ projection K n = projection K 2 := by
  classical
  let f := bbSubst K n hn γ
  let hf := @bbSubst_homog K _ _ n hn γ hγ
  let hc := bbSubst_cover K n hn γ hsum
  have ha : 0 < a := by omega
  let I := Σ d : PNat, A d
  let U (i : I) := Proj.basicOpen B (f i.2)
  have hU : ⨆ i, U i = ⊤ := by
    refine top_unique fun p _ => ?_
    obtain ⟨d, hd, x, hx, hp⟩ := hc p
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨d, hd⟩, x, hx⟩, hp⟩
  let 𝒰 := (Proj B).openCoverOfIsOpenCover U hU
  apply 𝒰.hom_ext
  intro i
  change I at i
  let s : MvPolynomial (Fin n) K := i.2
  have hs : s ∈ A i.1 := i.2.property
  have hd : 0 < (i.1 : ℕ) := i.1.property
  let e := Proj.basicOpenIsoSpec B (f s) (hf hs) (Nat.mul_pos ha hd)
  let ιB := Proj.awayι B (f s) (hf hs) (Nat.mul_pos ha hd)
  let ιA := Proj.awayι A s hs hd
  let g := bbMap K n hn γ hγ hsum
  change (U i).ι ≫ (g ≫ projection K n) = (U i).ι ≫ projection K 2
  have hι : e.inv ≫ (U i).ι = ιB := Proj.basicOpenIsoSpec_inv_ι B (f s) (hf hs) _
  have hg : ιB ≫ g = Spec.map (CommRingCat.ofHom (scaledAway f hf s)) ≫ ιA :=
    scaled_awayι f hf ha hc hs hd
  let cA := (fromZeroRingHom A (Submonoid.powers s)).comp (algebraMap K (A 0))
  let cB := (fromZeroRingHom B (Submonoid.powers (f s))).comp (algebraMap K (B 0))
  have hA : ιA ≫ projection K n = Spec.map (CommRingCat.ofHom cA) :=
    projection_on_chart hs hd
  have hB : ιB ≫ projection K 2 = Spec.map (CommRingCat.ofHom cB) :=
    projection_on_chart (hf hs) (Nat.mul_pos ha hd)
  apply (cancel_epi e.inv).mp
  simp only [← Category.assoc, hι, hg]
  rw [Category.assoc, hA, hB, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun φ : K →+* Away B (f s) ↦ Spec.map (CommRingCat.ofHom φ))
  ext r : 1
  apply val_injective
  change Localization.mk (f (C r)) _ = Localization.mk (C r) _
  congr 1
  · exact eval₂Hom_C _ _ _
  · exact Subtype.ext (map_one f)

/-- The binary parametrization is proper since its source is proper over the base. -/
public theorem bbMap_proper : IsProper (bbMap K n hn γ hγ hsum) := by
  have : IsProper (bbMap K n hn γ hγ hsum ≫ projection K n) :=
    (bbMap_over (K := K) (hn := hn) hγ hsum).symm ▸ projection_isProper K 2
  have : IsProper (projection K n) := projection_isProper K n
  exact IsProper.of_comp _ (projection K n)

include hsum in
private theorem bbSubst_noSubsum
    (hne : ∀ J : Finset (Fin 2 ⊕ Fin (n - 1)), J.Nonempty → J ≠ Finset.univ →
      ∑ j ∈ J, browkinBrzezinskiForms n γ j ≠ 0)
    (J : Finset (Fin (n + 1))) (hJ : J.Nonempty) (hJu : J ≠ Finset.univ) :
    bbSubst K n hn γ (∑ j ∈ J, zeroSumCoord K n j) ≠ 0 := by
  classical
  rw [map_sum]
  simp only [bbSubst_coord K n hn γ hsum, bbForm, ← map_sum]
  intro he
  have hz := MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
    (he.trans (map_zero _).symm)
  let e := (bbIndex n hn).toEmbedding
  refine hne (J.map e) hJ.map ?_ ((Finset.sum_map J e _).trans hz)
  intro he
  apply hJu
  apply (Finset.card_eq_iff_eq_univ J).mp
  have hc : J.card = 2 + (n - 1) := by simpa using congrArg Finset.card he
  rw [Fintype.card_fin]
  omega

/-- The zero homogeneous prime on the source projective line. -/
@[expose] public def bbGeneric : ProjectiveSpectrum B where
  asHomogeneousIdeal := ⊥
  isPrime := by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance
  not_irrelevant_le := by
    intro h
    have hx := h (HomogeneousIdeal.mem_irrelevant_of_mem B Nat.one_pos (isHomogeneous_X K 0))
    exact X_ne_zero 0 (Ideal.mem_bot.mp hx)

/-- The generic image avoids the coordinate and proper subsum loci. -/
public theorem bbGeneric_outside
    (hne : ∀ J : Finset (Fin 2 ⊕ Fin (n - 1)), J.Nonempty → J ≠ Finset.univ →
      ∑ j ∈ J, browkinBrzezinskiForms n γ j ≠ 0) :
    bbMap K n hn γ hγ hsum (bbGeneric (K := K)) ∉ coordinateBoundary K n ∪ subsumLocus K n := by
  have test (x : MvPolynomial (Fin n) K) (hx : bbSubst K n hn γ x ≠ 0) :
      (bbMap K n hn γ hγ hsum (bbGeneric (K := K)) : ProjectiveSpectrum A) ∉
        ProjectiveSpectrum.zeroLocus A {x} := by
    have he := Set.ext_iff.mp (bbMap_preimage_zeroLocus (hn := hn) hγ hsum x)
      (bbGeneric (K := K) : Proj B)
    intro h
    have hm := he.mp (show (bbGeneric (K := K) : Proj B) ∈ _ from h)
    exact hx (Ideal.mem_bot.mp ((Set.singleton_subset_iff.mp hm)))
  rintro (hD | ⟨J, hJ, hJu, hB⟩)
  · apply test _ _ hD
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    have h' := bbSubst_noSubsum (K := K) (hn := hn) hsum hne {j} (Finset.singleton_nonempty j)
      (fun he => by have := congrArg Finset.card he; simp at this; omega)
    simpa using h'
  · apply test _ _ hB
    exact bbSubst_noSubsum (hn := hn) hsum hne J (Finset.card_pos.mp (by omega))
      (fun he => by simp [he] at hJu)

/-- The inverse image of the coordinate boundary consists of the three parameter zeros. -/
public theorem bbMap_preimage_boundary : bbMap K n hn γ hγ hsum ⁻¹' coordinateBoundary K n =
    ProjectiveSpectrum.zeroLocus B {X 0} ∪ ProjectiveSpectrum.zeroLocus B {X 1} ∪
      ProjectiveSpectrum.zeroLocus B {X 0 + X 1} := by
  classical
  rw [coordinateBoundary, bbMap_preimage_zeroLocus, map_prod]
  simp only [bbSubst_coord K n hn γ hsum]
  ext p
  change ProjectiveSpectrum B at p
  have hz (z : MvPolynomial (Fin 2) K) : p ∈ ProjectiveSpectrum.zeroLocus B {z} ↔
      z ∈ p.asHomogeneousIdeal.toIdeal :=
    (ProjectiveSpectrum.mem_zeroLocus B p _).trans Set.singleton_subset_iff
  simp only [Set.mem_union, hz, Ideal.IsPrime.prod_mem_iff]
  let q := p
  constructor
  · rintro ⟨j, -, hj⟩
    change MvPolynomial.map (algebraMap ℚ K) (browkinBrzezinskiForms n γ (bbIndex n hn j)) ∈
      q.asHomogeneousIdeal.toIdeal at hj
    cases h : bbIndex n hn j with
    | inl i =>
        rw [h] at hj
        simp only [browkinBrzezinskiForms, map_pow, MvPolynomial.map_X] at hj
        have hm := q.isPrime.mem_of_pow_mem _ hj
        revert hm
        fin_cases i <;> tauto
    | inr i =>
        rw [h] at hj
        simp only [browkinBrzezinskiForms, map_neg, map_mul, map_intCast, map_pow, map_add,
          MvPolynomial.map_X, Ideal.neg_mem_iff] at hj
        have hi : (i : ℕ) ≤ n - 2 := by have := i.isLt; omega
        have hu : IsUnit (γ i : MvPolynomial (Fin 2) K) := by
          rw [← map_intCast (C : K →+* MvPolynomial (Fin 2) K)]
          exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (hγ i hi))).map C
        rcases q.isPrime.mem_or_mem hj with h₁ | h₂
        · rw [Ideal.unit_mul_mem_iff_mem _ hu] at h₁
          exact Or.inl (q.isPrime.mem_or_mem (q.isPrime.mem_of_pow_mem _ h₁))
        · exact Or.inr (q.isPrime.mem_of_pow_mem _ h₂)
  · rintro ((hx | hy) | hxy)
    · refine ⟨0, Finset.mem_univ _, ?_⟩
      rw [bbForm_zero]
      exact Ideal.pow_mem_of_mem _ hx _ (by omega)
    · refine ⟨1, Finset.mem_univ _, ?_⟩
      rw [bbForm_one]
      exact Ideal.pow_mem_of_mem _ hy _ (by omega)
    · refine ⟨2, Finset.mem_univ _, ?_⟩
      rw [bbForm_two, Ideal.neg_mem_iff]
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hxy _ (by omega))

end BinaryForms

end

end AbcDConjecture.Threshold.BinaryCurve
