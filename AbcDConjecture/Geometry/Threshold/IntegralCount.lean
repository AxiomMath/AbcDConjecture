/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import AbcDConjecture.Geometry.Hyperplane
public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Vojta.Statements
public import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
import AbcDConjecture.Geometry.Coordinate
import AbcDConjecture.Geometry.Threshold.ChartRing
import AbcDConjecture.Geometry.Threshold.CoordinatePoint
import AbcDConjecture.Geometry.Threshold.IntegralBoundary
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Geometry.Threshold.ProjBaseChange
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # The exact truncated count on the integral coordinate model -/

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory.Limits IsDedekindDomain NumberField ProjCoefficientChange

noncomputable section

private abbrev emptyPrimes : Finset (HeightOneSpectrum (𝓞 ℚ)) := ∅

private abbrev CountBase := (emptyPrimes : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ

private abbrev countCoeff : CountBase →+* ℚ := CountBase.val.toRingHom

private lemma countCoeff_injective : Function.Injective countCoeff := Subtype.val_injective

private def countingModel (n : ℕ) : Vojta.CountingModel (projection ℚ n) where
  S₀ := ∅
  Y := Proj (homogeneousSubmodule (Fin n) CountBase)
  model := projection CountBase n
  proper := projection_isProper CountBase n
  j := Proj.map (gradedMap countCoeff) (irrelevant_le_map countCoeff)
  genericFibre := proj_map_isPullback (Fin n) countCoeff

private lemma countBase_intCast_surjective : Function.Surjective (Int.castRingHom CountBase) := by
  intro a
  have h : a.val ∈ (⊥ : Subalgebra (𝓞 ℚ) ℚ) := by
    rw [← integer_empty]
    have ha : a.val ∈ (emptyPrimes : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ := a.property
    simpa only [emptyPrimes, Finset.coe_empty] using ha
  obtain ⟨z, hz⟩ := Algebra.mem_bot.mp h
  let e : 𝓞 ℚ ≃+* ℤ := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  refine ⟨e z, Subtype.ext ?_⟩
  have he : ((e z : ℤ) : 𝓞 ℚ) = z := e.injective (by simp)
  change ((e z : ℤ) : ℚ) = a.val
  rw [← hz, ← he]
  simp

private def countBaseToInt : CountBase →+* ℤ :=
  (RingEquiv.ofBijective (Int.castRingHom CountBase)
    ⟨fun _ _ h ↦ Int.cast_injective (α := ℚ) (congrArg Subtype.val h),
      countBase_intCast_surjective⟩).symm.toRingHom

variable {F : Type} [Field F] [NumberField F]

private abbrev LocalInt (w : HeightOneSpectrum (𝓞 F)) := (w.valuation F).valuationSubring

private abbrev countLocalCoeff (w : HeightOneSpectrum (𝓞 F)) : CountBase →+* LocalInt w :=
  (Int.castRingHom _).comp countBaseToInt

private lemma countLocalCoeff_spec (w : HeightOneSpectrum (𝓞 F)) :
    Spec.map (CommRingCat.ofHom (LocalInt w).subtype) ≫
      Spec.map (CommRingCat.ofHom (countLocalCoeff w)) =
      Spec.algebraMap ℚ F ≫ Spec.map (CommRingCat.ofHom countCoeff) := by
  rw [← Spec.map_comp, Spec.algebraMap, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  obtain ⟨z, rfl⟩ := countBase_intCast_surjective a
  change ((LocalInt w).subtype.comp (countLocalCoeff w)) (z : CountBase) =
    ((algebraMap ℚ F).comp countCoeff) (z : CountBase)
  simp

private lemma primitive_unit_coordinate {n : ℕ} (w : HeightOneSpectrum (𝓞 F))
    (x : Fin (n + 1) → ℤ) (hx : IsPrimitiveRelation Finset.univ x) :
    ∃ i : Fin n, IsUnit (x i.succ : LocalInt w) := by
  classical
  by_contra! h
  let I := (IsLocalRing.maximalIdeal (LocalInt w)).comap (Int.castRingHom (LocalInt w))
  have hI (i : Fin n) : x i.succ ∈ I :=
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr (h i))
  have h0 : x 0 ∈ I := by
    have hs : x 0 + ∑ i : Fin n, x i.succ = 0 := by
      simpa only [Fin.sum_univ_succ] using hx.2.1
    rw [eq_neg_of_add_eq_zero_left hs]
    exact I.neg_mem (I.sum_mem fun i _ ↦ hI i)
  have hmem (i : Fin (n + 1)) : x i ∈ I := Fin.cases h0 hI i
  have hg : Submodule.IsPrincipal.generator I ∣ Finset.univ.gcd x :=
    Finset.dvd_gcd_iff.mpr fun i _ ↦ (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (hmem i)
  rw [hx.2.2] at hg
  have hone : (1 : ℤ) ∈ I := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mpr hg
  change (Int.castRingHom (LocalInt w)) 1 ∈ IsLocalRing.maximalIdeal (LocalInt w) at hone
  rw [map_one] at hone
  exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one hone

section FieldPoints

variable {n : ℕ}

private def minor {R : Type} [CommRing R] (a : Fin n → R) (i j : Fin n) :
    MvPolynomial (Fin n) R := C (a i) * X j - C (a j) * X i

private lemma minor_homogeneous {R : Type} [CommRing R] (a : Fin n → R) (i j : Fin n) :
    (minor a i j).IsHomogeneous 1 :=
  ((isHomogeneous_C _ _).mul (isHomogeneous_X R j)).sub
    ((isHomogeneous_C _ _).mul (isHomogeneous_X R i))

private lemma chartRatio_self (R : Type) [CommRing R] (i : Fin n) : chartRatio R i i = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [chartRatio, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_one,
    Localization.mk_eq_mk', IsLocalization.mk'_self]

private lemma coordinateEval_ext {R S : Type} [CommRing R] [CommRing S] (i : Fin n)
    {g h : coordinateChart R i →+* S}
    (hC : ∀ r : R, g (algebraMap (homogeneousSubmodule (Fin n) R 0) (coordinateChart R i)
      (algebraMap R (homogeneousSubmodule (Fin n) R 0) r)) =
      h (algebraMap (homogeneousSubmodule (Fin n) R 0) (coordinateChart R i)
        (algebraMap R (homogeneousSubmodule (Fin n) R 0) r)))
    (hX : ∀ j : Fin n, g (chartRatio R i j) = h (chartRatio R i j)) : g = h := by
  obtain ⟨e, heC, heX⟩ := projective_chart R (Fin n) i
  have hcomp : g.comp e.toRingHom = h.comp e.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change g (e (C r)) = h (e (C r))
      rw [heC]
      exact hC r
    · intro j
      change g (e (X j)) = h (e (X j))
      rw [heX]
      exact hX j.val
  ext y : 1
  obtain ⟨z, rfl⟩ := e.surjective y
  exact DFunLike.congr_fun hcomp z

private lemma chart_of_minors (a : Fin n → ℚ) (i : Fin n) (hi : a i ≠ 0)
    (z : Proj (homogeneousSubmodule (Fin n) ℚ))
    (hz : ∀ j, z ∈ ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) ℚ)
      {minor a i j}) : z ∈ (chartInclusion ℚ i).opensRange := by
  unfold chartInclusion
  rw [Proj.opensRange_awayι]
  change X i ∉ z.asHomogeneousIdeal.toIdeal
  intro hxi
  have hvars (j : Fin n) : X j ∈ z.asHomogeneousIdeal.toIdeal := by
    have hm : minor a i j ∈ z.asHomogeneousIdeal.toIdeal := hz j (Set.mem_singleton _)
    have hsum := z.asHomogeneousIdeal.toIdeal.add_mem hm
      (z.asHomogeneousIdeal.toIdeal.mul_mem_left (C (a j)) hxi)
    rw [minor, sub_add_cancel] at hsum
    exact (Ideal.unit_mul_mem_iff_mem _ ((isUnit_iff_ne_zero.mpr hi).map C)).mp hsum
  apply z.not_irrelevant_le
  apply toIdeal_le_toIdeal_iff.mp
  exact irrelevant_le_span_X.trans (Ideal.span_le.mpr (Set.range_subset_iff.mpr hvars))

private lemma eq_coordinatePoint_of_minors (a : Fin n → ℚ) (i : Fin n) (hi : a i ≠ 0)
    (p : Vojta.Pt (projection ℚ n) F)
    (hp : ∀ j, p.val (IsLocalRing.closedPoint F) ∈
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) ℚ) {minor a i j}) :
    p.val = coordinatePoint (algebraMap ℚ F) (fun j ↦ algebraMap ℚ F (a j)) i
      ((isUnit_iff_ne_zero.mpr hi).map (algebraMap ℚ F)) := by
  have hr : Set.range p.val ⊆ Set.range (chartInclusion ℚ i) := by
    rintro _ ⟨b, rfl⟩
    have hb : b = IsLocalRing.closedPoint F := Subsingleton.elim _ _
    rw [hb]
    exact chart_of_minors a i hi _ hp
  let v := IsOpenImmersion.lift (chartInclusion ℚ i) p.val hr
  let g := (Spec.preimage v).hom
  have hv : Spec.map (CommRingCat.ofHom g) ≫ chartInclusion ℚ i = p.val := by
    rw [show CommRingCat.ofHom g = Spec.preimage v from rfl, Spec.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ _
  have hC : ∀ r : ℚ, g (algebraMap (homogeneousSubmodule (Fin n) ℚ 0) (coordinateChart ℚ i)
      (algebraMap ℚ (homogeneousSubmodule (Fin n) ℚ 0) r)) = algebraMap ℚ F r := by
    have h := congrArg (fun t ↦ t ≫ projection ℚ n) hv
    rw [Category.assoc, chartInclusion_projection, ← Spec.map_comp, p.property] at h
    have he := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
    exact DFunLike.congr_fun he
  let b : Fin n → F := fun j ↦ g (chartRatio ℚ i j)
  have hbi : b i = 1 := by simp only [b, chartRatio_self, map_one]
  have hub : IsUnit (b i) := hbi ▸ isUnit_one
  have hgb : g = coordinateEval (algebraMap ℚ F) b i hub := by
    apply coordinateEval_ext i
    · intro r
      exact (hC r).trans (coordinateEval_C _ _ _ _ _).symm
    · intro j
      have h := coordinateEval_chartRatio (algebraMap ℚ F) b i j hub
      rwa [hbi, mul_one, eq_comm] at h
  have hb : p.val = coordinatePoint (algebraMap ℚ F) b i hub := by
    rw [← hv, hgb, coordinatePoint]
  have hm (j : Fin n) : algebraMap ℚ F (a i) * b j = algebraMap ℚ F (a j) := by
    have hj := hp j
    rw [hb, coordinatePoint_mem_zeroLocus_iff _ _ _ _ _ (minor_homogeneous a i j)] at hj
    have hzero : (IsLocalRing.closedPoint F).asIdeal = ⊥ :=
      Ideal.eq_bot_of_prime _
    simpa only [hzero, Ideal.mem_bot, minor, map_sub, map_mul, eval₂Hom_C, coe_eval₂Hom,
      eval₂_X, hbi, mul_one, sub_eq_zero] using hj
  rw [← hv, coordinatePoint]
  congr 2
  apply CommRingCat.hom_ext
  apply coordinateEval_ext i
  · intro r
    exact (hC r).trans (coordinateEval_C (algebraMap ℚ F) _ i
      ((isUnit_iff_ne_zero.mpr hi).map (algebraMap ℚ F)) r).symm
  · intro j
    have hai : algebraMap ℚ F (a i) ≠ 0 := (map_ne_zero (algebraMap ℚ F)).mpr hi
    change b j = coordinateEval (algebraMap ℚ F) (fun j ↦ algebraMap ℚ F (a j)) i
      ((isUnit_iff_ne_zero.mpr hi).map (algebraMap ℚ F)) (chartRatio ℚ i j)
    apply mul_right_cancel₀ hai
    rw [coordinateEval_chartRatio, mul_comm]
    exact hm j

end FieldPoints

section Reduction

variable {n : ℕ}

private abbrev localGeneric (w : HeightOneSpectrum (𝓞 F)) :
    Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of (LocalInt w)) :=
  Spec.map (CommRingCat.ofHom (LocalInt w).subtype)

private def coordinateReduction (w : HeightOneSpectrum (𝓞 F)) (x : Fin (n + 1) → ℤ)
    (i : Fin n) (hi : IsUnit (x i.succ : LocalInt w)) :
    Spec (CommRingCat.of (LocalInt w)) ⟶ (countingModel n).Y :=
  coordinatePoint (countLocalCoeff w) (fun j ↦ (x j.succ : LocalInt w)) i hi

private lemma coordinateReduction_extends (w : HeightOneSpectrum (𝓞 F)) (x : Fin (n + 1) → ℤ)
    (i : Fin n) (hi : IsUnit (x i.succ : LocalInt w)) (hi' : x i.succ ≠ 0)
    (p : Vojta.Pt (projection ℚ n) F)
    (hp : ∀ k j, p.val (IsLocalRing.closedPoint F) ∈
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) ℚ)
        {minor (fun j ↦ (x j.succ : ℚ)) k j}) :
    localGeneric w ≫ coordinateReduction w x i hi = p.val ≫ (countingModel n).j := by
  let M := countingModel n
  let y := coordinateReduction w x i hi
  have hcomm : (localGeneric w ≫ y) ≫ M.model =
      Spec.algebraMap ℚ F ≫ Spec.map (CommRingCat.ofHom countCoeff) := by
    rw [Category.assoc]
    change localGeneric w ≫ (coordinatePoint _ _ _ _ ≫ projection CountBase n) = _
    rw [coordinatePoint_projection, countLocalCoeff_spec]
  let q : Vojta.Pt (projection ℚ n) F :=
    ⟨M.genericFibre.lift (localGeneric w ≫ y) (Spec.algebraMap ℚ F) hcomm,
      M.genericFibre.lift_snd _ _ _⟩
  have hq : q.val ≫ M.j = localGeneric w ≫ y := M.genericFibre.lift_fst _ _ _
  have hl (j : Fin n) : q.val (IsLocalRing.closedPoint F) ∈
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) ℚ)
        {minor (fun j ↦ (x j.succ : ℚ)) i j} := by
    let a : Fin n → CountBase := fun j ↦ (x j.succ : CountBase)
    have hmap : map countCoeff (minor a i j) = minor (fun j ↦ (x j.succ : ℚ)) i j := by
      simp only [minor, map_sub, map_mul, map_X, a, map_intCast]
    rw [← hmap, ← preimage_zeroLocus countCoeff (minor a i j)]
    change (q.val ≫ M.j) (IsLocalRing.closedPoint F) ∈
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) CountBase) {minor a i j}
    rw [hq]
    change coordinatePoint (countLocalCoeff w) (fun k ↦ (x k.succ : LocalInt w)) i hi
      (localGeneric w (IsLocalRing.closedPoint F)) ∈ _
    apply (coordinatePoint_mem_zeroLocus_iff _ _ _ _ _ (minor_homogeneous a i j)).mpr
    have he : eval₂Hom (countLocalCoeff w) (fun k ↦ (x k.succ : LocalInt w)) (minor a i j) = 0 := by
      simp only [minor, map_sub, map_mul, coe_eval₂Hom, eval₂_X, a, map_intCast]
      rw [mul_comm, sub_self]
    rw [he]
    exact Ideal.zero_mem _
  have heq : q.val = p.val :=
    (eq_coordinatePoint_of_minors _ i (Int.cast_ne_zero.mpr hi') q hl).trans
      (eq_coordinatePoint_of_minors _ i (Int.cast_ne_zero.mpr hi') p (hp i)).symm
  rw [← hq, heq]

/-- Absolute separatedness of polynomial `Proj` makes agreement over an additional base
unnecessary. The generic point map is dominant by injectivity of the valuation-ring inclusion. -/
private lemma coordinateReduction_unique (w : HeightOneSpectrum (𝓞 F))
    {y z : Spec (CommRingCat.of (LocalInt w)) ⟶ (countingModel n).Y}
    (h : localGeneric w ≫ y = localGeneric w ≫ z) : y = z := by
  have : IsDominant (localGeneric w) := by
    constructor
    change DenseRange (PrimeSpectrum.comap (LocalInt w).subtype)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot (LocalInt w).subtype).mp (LocalInt w).subtype_injective]
    exact bot_le
  have : (countingModel n).Y.IsSeparated := by
    change (Proj (homogeneousSubmodule (Fin n) CountBase)).IsSeparated
    infer_instance
  exact ext_of_isDominant (localGeneric w) h

private lemma eval_zeroSumCoord_int {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : Fin (n + 1) → ℤ) (hx : ∑ j, x j = 0) (j : Fin (n + 1)) :
    eval₂Hom φ (fun k ↦ (x k.succ : S)) (zeroSumCoord R n j) = (x j : S) := by
  refine Fin.cases ?_ (fun k ↦ eval₂_X _ _ k) j
  change eval₂Hom φ _ (-(∑ k : Fin n, X k)) = _
  simp only [map_neg, map_sum, coe_eval₂Hom, eval₂_X]
  have hs : x 0 + ∑ k : Fin n, x k.succ = 0 := by simpa only [Fin.sum_univ_succ] using hx
  have ht := congrArg (fun z : ℤ ↦ (z : S)) (eq_neg_of_add_eq_zero_left hs).symm
  simpa only [Int.cast_neg, Int.cast_sum] using ht

private lemma coordinateReduction_mem_boundary (w : HeightOneSpectrum (𝓞 F))
    (x : Fin (n + 1) → ℤ) (hx : ∑ j, x j = 0)
    (i : Fin n) (hi : IsUnit (x i.succ : LocalInt w)) :
    coordinateReduction w x i hi (IsLocalRing.closedPoint (LocalInt w)) ∈
      coordinateBoundary CountBase n ↔ ∃ j, w.valuation F (x j : F) < 1 := by
  have hh (j : Fin (n + 1)) : (zeroSumCoord CountBase n j).IsHomogeneous 1 := by
    refine Fin.cases ?_ (fun k ↦ isHomogeneous_X CountBase k) j
    exact (IsHomogeneous.sum _ _ _ fun _ _ ↦ isHomogeneous_X CountBase _).neg
  have hprod : (∏ j, zeroSumCoord CountBase n j).IsHomogeneous (n + 1) := by
    simpa using IsHomogeneous.prod Finset.univ (zeroSumCoord CountBase n) (fun _ ↦ 1)
      (fun j _ ↦ hh j)
  change coordinatePoint (countLocalCoeff w) (fun j ↦ (x j.succ : LocalInt w)) i hi
    (IsLocalRing.closedPoint (LocalInt w)) ∈
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) CountBase)
        {∏ j, zeroSumCoord CountBase n j} ↔ _
  rw [coordinatePoint_mem_zeroLocus_iff _ _ _ _ _ hprod, map_prod]
  simp only [eval_zeroSumCoord_int _ x hx]
  change (∏ j, (x j : LocalInt w)) ∈ IsLocalRing.maximalIdeal (LocalInt w) ↔ _
  rw [Ideal.IsPrime.prod_mem_iff]
  simp only [Finset.mem_univ, true_and, Valuation.mem_maximalIdeal_iff]
  rfl

private lemma valuations_vary_iff (w : HeightOneSpectrum (𝓞 F))
    (x : Fin (n + 1) → ℤ) (i : Fin n) (hi : IsUnit (x i.succ : LocalInt w)) :
    (∃ j, w.valuation F (x j : F) < 1) ↔
      ¬ ∀ j k, w.valuation F (x j : F) = w.valuation F (x k : F) := by
  have hle (j : Fin (n + 1)) : w.valuation F (x j : F) ≤ 1 :=
    w.valuation_le_one (x j : 𝓞 F)
  have heq : w.valuation F (x i.succ : F) = 1 := by
    apply le_antisymm (hle _)
    apply le_of_not_gt
    intro hlt
    have hm : (x i.succ : LocalInt w) ∈ IsLocalRing.maximalIdeal (LocalInt w) :=
      (Valuation.mem_maximalIdeal_iff F (w.valuation F)).mpr hlt
    exact IsLocalRing.notMem_maximalIdeal.mpr hi hm
  constructor
  · rintro ⟨j, hj⟩ h
    exact hj.ne ((h j i.succ).trans heq)
  · contrapose!
    intro h j k
    exact (le_antisymm (hle j) (h j)).trans (le_antisymm (hle k) (h k)).symm

private lemma count_hit_iff (hn : 2 ≤ n) (w : HeightOneSpectrum (𝓞 F))
    (x : Fin (n + 1) → ℤ) (hx : IsPrimitiveRelation Finset.univ x)
    (p : Vojta.Pt (projection ℚ n) F)
    (hp : ∀ i j, p.val (IsLocalRing.closedPoint F) ∈
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) ℚ)
        {minor (fun k ↦ (x k.succ : ℚ)) i j}) :
    Vojta.Hit (countingModel n) (coordinateBoundary ℚ n) p w ↔
      ¬ ∀ j k, w.valuation F (x j : F) = w.valuation F (x k : F) := by
  obtain ⟨i, hi⟩ := primitive_unit_coordinate w x hx
  let y := coordinateReduction w x i hi
  have hgen := coordinateReduction_extends w x i hi (hx.1 _ (Finset.mem_univ _)) p hp
  have hclosure : closure ((countingModel n).j '' coordinateBoundary ℚ n) =
      coordinateBoundary CountBase n := integral_boundary countCoeff countCoeff_injective n hn
  rw [← valuations_vary_iff w x i hi, ← coordinateReduction_mem_boundary w x hx.2.1 i hi]
  constructor
  · rintro ⟨_, z, hz, hD⟩
    have he : z = y := coordinateReduction_unique w (hz.trans hgen.symm)
    rwa [he, hclosure] at hD
  · intro hy
    refine ⟨by simp [Vojta.Good, countingModel], y, hgen, ?_⟩
    rwa [hclosure]

end Reduction

/-- The empty-`S` projective model counts exactly the primes where the valuations of the
full tuple are not constant. The minors specify the actual point over the given number field. -/
public theorem integral_count (n : ℕ) (hn : 2 ≤ n) :
    ∃ M : Vojta.CountingModel (projection ℚ n), M.S₀ = ∅ ∧
      ∀ (F : Type) [Field F] [NumberField F] (x : Fin (n + 1) → ℤ),
        IsPrimitiveRelation Finset.univ x → ∀ p : Vojta.Pt (projection ℚ n) F,
        (∀ i j : Fin n, p.val (IsLocalRing.closedPoint _) ∈
          ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) ℚ)
            {C (x i.succ : ℚ) * X j - C (x j.succ : ℚ) * X i}) →
          Vojta.count M (coordinateBoundary ℚ n) p =
            Vojta.Unbounded.radical (fun i ↦ (x i : F)) := by
  classical
  refine ⟨countingModel n, rfl, fun F _ _ x hx p hp ↦ ?_⟩
  unfold Vojta.count Vojta.Unbounded.radical
  rw [div_eq_mul_inv, finsum_mul]
  apply congrArg finsum
  funext w
  have hw := count_hit_iff hn w x hx p hp
  by_cases h : ∀ j k, w.valuation F (x j : F) = w.valuation F (x k : F)
  · simp only [hw, ite_eq_right (not_not_intro h), ite_eq_left h, zero_mul]
  · simp only [hw, ite_eq_left h, ite_eq_right h, Vojta.logAbsoluteNorm, div_eq_mul_inv]

end

end AbcDConjecture.Threshold
