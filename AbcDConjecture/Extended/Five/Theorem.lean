/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Extended.Weights
import AbcDConjecture.Arithmetic.Nterms
import AbcDConjecture.Arithmetic.Relation
import AbcDConjecture.Extended.Five.CurvePatch
import AbcDConjecture.Extended.Five.SurfacePatch
import AbcDConjecture.Geometry.Coordinate
import AbcDConjecture.Geometry.Hyperplane
import AbcDConjecture.Geometry.OpenCoverDimension
import AbcDConjecture.Geometry.Plane.GenericSubvariety
import AbcDConjecture.Geometry.Threshold.ChartRing
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Geometry.Threshold.ProjCoefficientMap
import AbcDConjecture.Geometry.Threshold.ProjectiveModel
import AbcDConjecture.Geometry.Threshold.ProjectivePoints
import AbcDConjecture.Transcendence.Geo.Point.Section
import AbcDConjecture.Vojta.Geometry.NoetherianInduction
import AbcDConjecture.Vojta.Geometry.Scheme.GeometricIntegrality
import AbcDConjecture.Vojta.KrullDimension
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.SuccPred.ENat
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Topology.KrullDimension

/-! # Theorem 7.1: five terms with a floor of three at each bad prime -/

open AlgebraicGeometry CategoryTheory MvPolynomial UniqueFactorizationMonoid

namespace AbcDConjecture.Extended

open Threshold

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev A := homogeneousSubmodule (Fin 4) ℚ
private abbrev P3 := Proj A
private abbrev boundary : Set P3 := coordinateBoundary ℚ 4 ∪ subsumLocus ℚ 4
private abbrev tail (x : Fin 5 → ℤ) (j : Fin 4) : ℚ := x j.succ
private abbrev fivePoint (x : Fin 5 → ℤ) (hx : IsPrimitiveRelation Finset.univ x) :=
  fieldCoordinatePoint (tail x) 0 (Int.cast_ne_zero.mpr (hx.1 _ (Finset.mem_univ _)))
private abbrev support (x : Fin 5 → ℤ) (hx : IsPrimitiveRelation Finset.univ x) : P3 :=
  (fivePoint x hx).val (IsLocalRing.closedPoint ℚ)
private abbrev height (x : Fin 5 → ℤ) : ℝ := (Finset.univ.sup fun j ↦ (x j).natAbs : ℕ)
private abbrev ordinaryRad (x : Fin 5 → ℤ) : ℕ := radical (∏ j, (x j).natAbs)

private theorem proj_dim : topologicalKrullDim P3 = 3 := by
  classical
  let V (i : Fin 4) := Proj.basicOpen A (X i)
  have hcov : ⨆ i, V i = ⊤ :=
    Proj.iSup_basicOpen_eq_top A X ProjCoefficientChange.irrelevant_le_span_X
  let U := P3.openCoverOfIsOpenCover V hcov
  have hU (i : Fin 4) : topologicalKrullDim (U.X i) = 3 := by
    let e := Proj.basicOpenIsoSpec A (X i) (isHomogeneous_X ℚ i) Nat.one_pos
    obtain ⟨f, _, _⟩ := projective_chart ℚ (Fin 4) i
    change topologicalKrullDim (V i).toScheme = 3
    rw [(Scheme.homeoOfIso e).isHomeomorph.topologicalKrullDim_eq]
    change topologicalKrullDim (PrimeSpectrum (HomogeneousLocalization.Away A (X i))) = 3
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← ringKrullDim_eq_of_ringEquiv f,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add]
    have hi : Nat.card {j : Fin 4 // j ≠ i} = 3 := by
      rw [← Nat.card_congr (finSuccAboveEquiv i)]
      simp
    exact_mod_cast hi
  exact le_antisymm (topologicalKrullDim_le_of_openCover U 3 fun i ↦ (hU i).le)
    ((hU 0).ge.trans (V 0).ι.isOpenEmbedding.isInducing.topologicalKrullDim_le)

private theorem zeroLocus_ne_univ {f : MvPolynomial (Fin 4) ℚ} (hf : f ≠ 0) :
    (ProjectiveSpectrum.zeroLocus A {f} : Set P3) ≠ Set.univ := by
  let η : ProjectiveSpectrum A :=
    { asHomogeneousIdeal := ⊥
      isPrime := Ideal.isPrime_bot
      not_irrelevant_le := fun h ↦ X_ne_zero (0 : Fin 4) (Ideal.mem_bot.mp
        (h (HomogeneousIdeal.mem_irrelevant_of_mem A Nat.one_pos (isHomogeneous_X ℚ 0)))) }
  intro he
  have h : η ∈ ProjectiveSpectrum.zeroLocus A {f} := he ▸ Set.mem_univ (η : P3)
  rw [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at h
  exact hf (Ideal.mem_bot.mp h)

private theorem coord_homogeneous (j : Fin 5) : (zeroSumCoord ℚ 4 j).IsHomogeneous 1 := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rw [zeroSumCoord_zero]
    exact (IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X ℚ i).neg
  · rw [zeroSumCoord_succ]
    exact isHomogeneous_X ℚ i

private theorem eval_coord (x : Fin 5 → ℤ) (hx : IsPrimitiveRelation Finset.univ x)
    (j : Fin 5) : eval (tail x) (zeroSumCoord ℚ 4 j) = (x j : ℚ) := by
  refine Fin.cases ?_ (fun i ↦ by simp [tail]) j
  have hs := hx.2.1
  rw [Fin.sum_univ_succ] at hs
  have h0 : x 0 = -(∑ i : Fin 4, x i.succ) := eq_neg_of_add_eq_zero_left hs
  simpa only [zeroSumCoord_zero, map_neg, map_sum, eval_X, tail, Int.cast_neg, Int.cast_sum]
    using (congrArg (fun z : ℤ ↦ (z : ℚ)) h0).symm

private theorem support_not_mem_boundary (x : Fin 5 → ℤ)
    (hx : IsPrimitiveRelation Finset.univ x) (hn : NoVanishingSubsum Finset.univ x) :
    support x hx ∉ boundary := by
  rintro (hb | hb)
  · change support x hx ∈ ProjectiveSpectrum.zeroLocus A {∏ j, zeroSumCoord ℚ 4 j} at hb
    have hH := IsHomogeneous.prod Finset.univ (zeroSumCoord ℚ 4) (fun _ ↦ 1)
      (fun j _ ↦ coord_homogeneous j)
    have he := (fieldCoordinatePoint_mem_zeroLocus (tail x) 0 _ hH).mp hb
    rw [map_prod] at he
    exact (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      rw [eval_coord x hx]
      exact Int.cast_ne_zero.mpr (hx.1 j (Finset.mem_univ _))) he
  · obtain ⟨I, hI, hI', hZ⟩ := hb
    have he := (fieldCoordinatePoint_mem_zeroLocus (tail x) 0 _
      (IsHomogeneous.sum I _ _ fun j _ ↦ coord_homogeneous j)).mp hZ
    rw [map_sum] at he
    simp_rw [eval_coord x hx] at he
    apply hn I (Finset.card_pos.mp (by omega))
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun e ↦ by simp [e] at hI'⟩)
    apply Rat.intCast_injective
    simpa only [Int.cast_sum, Int.cast_zero] using he

private theorem height_eq_of_support_eq {x y : Fin 5 → ℤ}
    (hx : IsPrimitiveRelation Finset.univ x) (hy : IsPrimitiveRelation Finset.univ y)
    (hp : support x hx = support y hy) : height x = height y := by
  have hcross (j : Fin 5) : y (1 : Fin 5) * x j = x 1 * y j := by
    let f := C (y 1 : ℚ) * zeroSumCoord ℚ 4 j - C (y j : ℚ) * zeroSumCoord ℚ 4 1
    have hf : f.IsHomogeneous 1 :=
      ((coord_homogeneous j).C_mul _).sub ((coord_homogeneous 1).C_mul _)
    have he (z : Fin 5 → ℤ) (hz : IsPrimitiveRelation Finset.univ z) :
        eval (tail z) f = (y 1 : ℚ) * z j - (y j : ℚ) * z 1 := by
      simp only [f, map_sub, map_mul, eval_C, eval_coord z hz]
    have hyf : eval (tail y) f = 0 := by rw [he y hy, mul_comm, sub_self]
    have hxZ : support x hx ∈ ProjectiveSpectrum.zeroLocus A {f} :=
      hp ▸ (fieldCoordinatePoint_mem_zeroLocus (tail y) 0 _ hf).mpr hyf
    have hxF := (fieldCoordinatePoint_mem_zeroLocus (tail x) 0 _ hf).mp hxZ
    rw [he x hx, sub_eq_zero, mul_comm (y j : ℚ)] at hxF
    apply Rat.intCast_injective
    simpa only [Int.cast_mul] using hxF
  have hg := congrArg (Finset.univ.gcd (α := ℤ)) (funext hcross)
  rw [Finset.gcd_mul_left, Finset.gcd_mul_left, hx.2.2, hy.2.2, mul_one, mul_one,
    ← Int.abs_eq_normalize, ← Int.abs_eq_normalize, Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hg
  have habs : (y 1).natAbs = (x 1).natAbs := by exact_mod_cast hg
  apply congrArg (fun v : Fin 5 → ℕ ↦ ((Finset.univ.sup v : ℕ) : ℝ))
  funext j
  have hj := congrArg Int.natAbs (hcross j)
  rw [Int.natAbs_mul, Int.natAbs_mul, habs] at hj
  exact Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr (hx.1 _ (Finset.mem_univ _))) hj

private theorem one_le_weighted (b : ℕ) (x : Fin 5 → ℤ) : 1 ≤ weightedRadical b x := by
  unfold weightedRadical
  exact Finset.one_le_prod fun p hp ↦ Nat.one_le_pow _ _ (Nat.pos_of_mem_primeFactors hp)

private theorem weighted_mono {a b : ℕ} (hab : a ≤ b) (x : Fin 5 → ℤ) :
    weightedRadical a x ≤ weightedRadical b x := by
  unfold weightedRadical
  exact Finset.prod_le_prod fun p hp ↦
    Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors hp) (max_le_max_right _ hab)

private theorem ordinaryRad_pow_le_weighted (b : ℕ) (x : Fin 5 → ℤ) :
    ordinaryRad x ^ b ≤ weightedRadical b x := by
  unfold ordinaryRad weightedRadical
  rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
  exact Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors hp)
    (le_max_left _ _)

/-- Theorem 7.1 for primitive five-term relations without a vanishing proper subsum. -/
public theorem five (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x : Fin (4 + 1) → ℤ, IsPrimitiveRelation Finset.univ x →
      NoVanishingSubsum Finset.univ x → ((Finset.univ.sup (fun i ↦ (x i).natAbs) : ℕ) : ℝ) ≤
        C * (weightedRadical 3 x : ℝ) ^ (1 + ε) := by
  classical
  let π := projection ℚ 4
  let : IsProper π := projection_isProper ℚ 4
  let : IsLocallyNoetherian P3 := LocallyOfFiniteType.isLocallyNoetherian π
  let : CompactSpace P3 := QuasiCompact.compactSpace_of_compactSpace π
  let : IsNoetherian P3 := ⟨⟩
  let : IsIntegral P3 := polynomial_proj_isIntegral ℚ (Fin 4)
  let η := min 1 ε / 2
  have hη : η ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨half_pos (lt_min zero_lt_one hε),
      (half_lt_self (lt_min zero_lt_one hε)).trans_le (min_le_left _ _)⟩
  have hηε : η ≤ ε :=
    (half_lt_self (lt_min zero_lt_one hε)).le.trans (min_le_right _ _)
  obtain ⟨f, C₀, hf, hfH, _, hfBound⟩ :=
    radical_bound_off_exceptionalHypersurface 4 (by decide) η hη
  let Z : Set P3 := ProjectiveSpectrum.zeroLocus A {f}
  have hZ : IsClosed Z := ProjectiveSpectrum.isClosed_zeroLocus _ _
  let D (x : Fin 5 → ℤ) : ℝ := (weightedRadical 3 x : ℝ) ^ (1 + ε)
  have hexp : 0 ≤ 1 + ε := by linarith
  have hD (x : Fin 5 → ℤ) : 1 ≤ D x := Real.one_le_rpow (by
    exact_mod_cast one_le_weighted 3 x) hexp
  have hrad (x : Fin 5 → ℤ) : 1 ≤ (ordinaryRad x : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (radical_ne_zero (a := ∏ j, (x j).natAbs))
  have hcube (x : Fin 5 → ℤ) : (ordinaryRad x : ℝ) ^ (3 : ℕ) ≤ weightedRadical 3 x := by
    exact_mod_cast ordinaryRad_pow_le_weighted 3 x
  have hambient (x : Fin 5 → ℤ) (hx : IsPrimitiveRelation Finset.univ x)
      (hz : support x hx ∉ Z) : height x ≤ max C₀ 0 * D x := by
    have hne := mt (fieldCoordinatePoint_mem_zeroLocus (tail x) 0 _ hfH).mpr hz
    have hle : (ordinaryRad x : ℝ) ^ (1 + η) ≤ D x := by
      have hr : (ordinaryRad x : ℝ) ≤ weightedRadical 3 x :=
        ((le_self_pow₀ (hrad x) (by decide : 3 ≠ 0))).trans (hcube x)
      exact (Real.rpow_le_rpow_of_exponent_le (hrad x) (by linarith : 1 + η ≤ 1 + ε)).trans
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hr hexp)
    exact (hfBound x hx hne).trans (mul_le_mul (le_max_left _ _) hle
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (le_max_right _ _))
  let P (z : P3) (C : ℝ) : Prop :=
    ∀ x (hx : IsPrimitiveRelation Finset.univ x), support x hx = z → height x ≤ C * D x
  have hmono (z : P3) : Monotone (P z) := by
    intro C C' hCC' h x hx he
    exact (h x hx he).trans (mul_le_mul_of_nonneg_right hCC' (zero_le_one.trans (hD x)))
  -- Noetherian induction reduces uniformity to a patch on each integral closed subscheme.
  have hstep {Y : Scheme.{0}} [IsIntegral Y] (i : Y ⟶ P3) [IsClosedImmersion i]
      (hi : i ⁻¹' boundary ≠ Set.univ) :
      ∃ T : Set Y, IsClosed T ∧ T ≠ Set.univ ∧ ∃ C : ℝ, ∀ y ∉ T, P (i y) C := by
    have hb : ¬ Set.range i ⊆ boundary := fun e ↦ hi (Set.preimage_eq_univ_iff.mpr e)
    by_cases hproper : i ⁻¹' Z ≠ Set.univ
    · refine ⟨i ⁻¹' Z, hZ.preimage i.continuous, hproper, max C₀ 0, ?_⟩
      intro y hy x hx he
      exact hambient x hx (he ▸ hy)
    -- The remaining strata lie in the proper ambient hypersurface.
    have hZrange : Set.range i ⊆ Z := Set.preimage_eq_univ_iff.mp (not_not.mp hproper)
    have hlt : topologicalKrullDim Y < (3 : ℕ) :=
      Plane.dim_lt_of_proper_closed i.isClosedEmbedding
        (fun e ↦ zeroLocus_ne_univ hf (Set.eq_univ_of_univ_subset (e ▸ hZrange))) proj_dim
    rcases subsingleton_or_nontrivial Y with hY | hY
    · -- A singleton stratum has at most one primitive height, even without a chosen sign.
      let y₀ : Y := Classical.arbitrary Y
      by_cases hpt : ∃ (x : Fin 5 → ℤ) (hx : IsPrimitiveRelation Finset.univ x), support x hx = i y₀
      · obtain ⟨x₀, hx₀, he₀⟩ := hpt
        refine ⟨∅, isClosed_empty, Set.empty_ne_univ, height x₀, ?_⟩
        intro y _ x hx he
        rw [Subsingleton.elim y y₀] at he
        rw [height_eq_of_support_eq hx hx₀ (he.trans he₀.symm)]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) (hD x)
      · refine ⟨∅, isClosed_empty, Set.empty_ne_univ, 0, ?_⟩
        intro y _ x hx he
        exact (hpt ⟨x, hx, he.trans (congrArg i (Subsingleton.elim y y₀))⟩).elim
    let S : Set Y := {y | ∃ p : Spec (.of ℚ) ⟶ Y, p ≫ (i ≫ π) = 𝟙 _ ∧ y ∈ Set.range p}
    by_cases hS : Dense S
    · let : GeometricallyIntegral (i ≫ π) := Vojta.Geometry.geom_integral_of_dense (i ≫ π) hS
      have hd₁ : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Y :=
        (WithBot.one_le_iff_pos _).mpr ((Vojta.nontrivial_iff_topologicalKrullDim_pos Y).mp hY)
      by_cases hd : topologicalKrullDim Y = 1
      · obtain ⟨C, hC⟩ := five_curve_patch i hd hb ε hε
        refine ⟨∅, isClosed_empty, Set.empty_ne_univ, max C 0, ?_⟩
        intro y _ x hx he
        have h := hC x hx ⟨y, he.symm⟩
        exact h.trans (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast weighted_mono (by decide : 0 ≤ 3) x) hexp)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) (le_max_right _ _))
      · have hd₂ : topologicalKrullDim Y = 2 := le_antisymm
          (ENat.WithBot.lt_add_one_iff.mp hlt)
          (ENat.WithBot.add_one_le_iff.mpr (lt_of_le_of_ne hd₁ (Ne.symm hd)))
        obtain ⟨T, C, hT, hTne, hC⟩ := five_surface_patch i hd₂ hb ε hε
        refine ⟨T, hT, hTne, max C 0, ?_⟩
        intro y hy x hx he
        have h := hC x hx ⟨y, hy, he.symm⟩
        have hpow : (ordinaryRad x : ℝ) ^ (3 * (1 + ε)) ≤ D x := by
          rw [Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_ofNat]
          exact Real.rpow_le_rpow (by positivity) (hcube x) hexp
        exact h.trans (mul_le_mul (le_max_left _ _) hpow
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) (le_max_right _ _))
    · -- If rational points are not dense, their closure is a proper closed exception.
      refine ⟨closure S, isClosed_closure, fun e ↦ hS (dense_iff_closure_eq.mpr e), 0, ?_⟩
      intro y hy x hx he
      let p := fivePoint x hx
      obtain ⟨q, hq⟩ := AbcDConjecture.AlgebraicGeometry.IsClosedImmersion.exists_lift_of_reduced
        p.val i (by
          rintro _ ⟨s, rfl⟩
          rw [Subsingleton.elim s (IsLocalRing.closedPoint ℚ)]
          exact ⟨y, he.symm⟩)
      have hbase : p.val ≫ π = 𝟙 _ := by simpa [Spec.algebraMap] using p.property
      have hqy : q (IsLocalRing.closedPoint ℚ) = y := i.isClosedEmbedding.injective
        ((congrArg (fun g : Spec (.of ℚ) ⟶ P3 ↦ g (IsLocalRing.closedPoint ℚ)) hq).trans he)
      exact (hy (subset_closure (show y ∈ S from ⟨q, by rw [← Category.assoc, hq, hbase],
        _, hqy⟩))).elim
  obtain ⟨E, _, hE, C, hC⟩ := Vojta.Geometry.globalize boundary P hmono hstep
  exact ⟨C, fun x hx hn ↦ hC (support x hx) (fun he ↦ support_not_mem_boundary x hx hn (hE he))
    x hx rfl⟩

end

end AbcDConjecture.Extended
