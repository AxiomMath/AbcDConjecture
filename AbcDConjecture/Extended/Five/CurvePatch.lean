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
public import AbcDConjecture.Geometry.Hyperplane
public import AbcDConjecture.Geometry.Threshold.ProjectivePoints
import AbcDConjecture.Extended.Five.DeficientCurve
import AbcDConjecture.Extended.Five.Dimension
import AbcDConjecture.Extended.Granville.FullSpan
import AbcDConjecture.Extended.Layers.Transfer
import AbcDConjecture.Extended.Local.Cap
import AbcDConjecture.Geometry.Plane.GenericSubvariety
import AbcDConjecture.Geometry.Plane.Places.FieldOne
import AbcDConjecture.Geometry.Plane.SignedPowerRelations
import AbcDConjecture.Geometry.Threshold.ChartRing
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Geometry.Threshold.ProjBaseChange
import AbcDConjecture.Remarks.Fermat.Curves.LineGenus
import AbcDConjecture.Transcendence.Basic
import AbcDConjecture.Transcendence.Geo.Point.Section
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.PrimeIdeals
import AbcDConjecture.Vojta.Unbounded.Four.Normalization
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases

/-! # Arithmetic curve strata in Theorem 7.1 -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped BigOperators

namespace AbcDConjecture.Extended

open Threshold Threshold.ProjCoefficientChange
open Transcendence (qbar)
open Vojta.Unbounded.Four

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem five_slope {F : Type} [Field F] [Algebra qbar F] [IsCurve qbar F]
    (y : Fin 5 → F) (hzero : y 0 = 1) (hy : ∀ j, y j ≠ 0) (hs : ∑ j, y j = 0)
    (hsub : NoVanishingSubsum Finset.univ y)
    (hgen : IntermediateField.adjoin qbar (Set.range y) = ⊤) :
    ∃ T : ℕ, 0 < T ∧ deg (lineDiv qbar y) ≤ (T : ℤ) * (2 * (genus qbar F : ℤ) - 2) +
      ∑ᶠ P : Place qbar F, ((min T (weight (fun j ↦ P.ord (y j))) : ℕ) : ℤ) := by
  classical
  let S := Submodule.span qbar (Set.range y)
  let q := Module.finrank qbar S
  have hmem (j : Fin 5) : y j ∈ S := Submodule.subset_span (Set.mem_range_self j)
  obtain ⟨j, hj⟩ := exists_nonconstant_of_adjoin_range hgen
  let b : Fin 2 → F := ![y j, 1]
  have hli : LinearIndependent qbar b := by
    apply linearIndependent_fin2.mpr
    refine ⟨one_ne_zero, fun c h ↦ hj ⟨c, ?_⟩⟩
    simpa [b, Algebra.smul_def] using h
  have hb : Submodule.span qbar (Set.range b) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    fin_cases r
    · exact hmem j
    · change (1 : F) ∈ S
      rw [← hzero]
      exact hmem 0
  have : Module.Finite qbar S := Module.Finite.span_of_finite qbar (Set.finite_range y)
  have hlo : 2 ≤ q := by
    simpa only [finrank_span_eq_card hli, Fintype.card_fin] using Submodule.finrank_mono hb
  let z : Fin 4 → S := fun r ↦ ⟨y r.succ, hmem _⟩
  have hspan : Submodule.span qbar (Set.range z) = ⊤ := by
    apply eq_top_iff.mpr
    intro t _
    have ht : (t : F) ∈ S := t.property
    change (t : F) ∈ Submodule.span qbar (Set.range y) at ht
    refine Submodule.span_induction (p := fun w hw ↦ (⟨w, hw⟩ : S) ∈ _) ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨r, rfl⟩
      refine Fin.cases ?_ (fun a ↦ Submodule.subset_span (Set.mem_range_self a)) r
      have hz0 : (⟨y 0, hmem 0⟩ : S) = -∑ j, z j := by
        apply Subtype.val_injective
        rw [Submodule.coe_neg, Submodule.coe_sum]
        change y 0 = -∑ r : Fin 4, y r.succ
        exact eq_neg_of_add_eq_zero_left (by simpa only [Fin.sum_univ_succ] using hs)
      rw [hz0]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ ↦
        Submodule.subset_span (Set.mem_range_self j))
    · exact Submodule.zero_mem _
    · exact fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂
    · exact fun c _ _ h ↦ Submodule.smul_mem _ c h
  have hhi : q ≤ 4 := by simpa using finrank_le_of_span_eq_top hspan
  by_cases he : q = 4
  · refine ⟨Nat.choose 4 2, by decide, ?_⟩
    simpa only [min_eq_right (weight_bounds (n := 4) _).2] using
      fullSpan_weight_bound (n := 4) (by decide) y hy hs he
  · have hcut : q.choose 2 ≤ 4 - 1 := by
      have h : q = 2 ∨ q = 3 := by omega
      rcases h with h | h <;> rw [h] <;> decide
    obtain ⟨T, hT, _, h⟩ := deficient_curve_weight_bound y hy hs hsub hlo hcut
    exact ⟨T, hT, by simpa only [Nat.cast_min] using h⟩

private theorem chartRing_ext {K L : Type} [Field K] [Field L] {j : Fin 4}
    (m m' : coordinateChart K j →+* L)
    (hc : ∀ c : K,
      m (algebraMap (homogeneousSubmodule (Fin 4) K 0) (coordinateChart K j)
        (algebraMap K (homogeneousSubmodule (Fin 4) K 0) c)) =
      m' (algebraMap (homogeneousSubmodule (Fin 4) K 0) (coordinateChart K j)
        (algebraMap K (homogeneousSubmodule (Fin 4) K 0) c)))
    (hx : ∀ l, m (chartRatio K j l) = m' (chartRatio K j l)) : m = m' := by
  obtain ⟨e, heC, heX⟩ := projective_chart K (Fin 4) j
  have h : m.comp e.toRingHom = m'.comp e.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        heC] using hc c
    · intro l
      change m (e (X l)) = m' (e (X l))
      rw [heX]
      exact hx l.val
  ext1 a
  obtain ⟨b, rfl⟩ := e.surjective a
  exact RingHom.congr_fun h b

/-- In the proof of Theorem 7.1, the exact (floor-zero) weights suffice on each geometrically
integral nondegenerate curve. The constant is uniform in the integer tuple on this curve. -/
public theorem five_curve_patch {Y : Scheme.{0}}
    (i : Y ⟶ Proj (homogeneousSubmodule (Fin 4) ℚ)) [IsClosedImmersion i]
    [GeometricallyIntegral (i ≫ projection ℚ 4)] (hd : topologicalKrullDim Y = 1)
    (ho : ¬ Set.range i ⊆ coordinateBoundary ℚ 4 ∪ subsumLocus ℚ 4)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (x : Fin 5 → ℤ) (hx : IsPrimitiveRelation Finset.univ x),
      let p := fieldCoordinatePoint (k := ℚ) (fun j : Fin 4 ↦ (x j.succ : ℚ)) 0
        (Int.cast_ne_zero.mpr (hx.1 _ (Finset.mem_univ _)))
      p.val (IsLocalRing.closedPoint ℚ) ∈ Set.range i →
        (Finset.univ.sup (fun j ↦ (x j).natAbs) : ℕ) ≤ C * (weightedRadical 0 x : ℝ) ^ (1 + ε) := by
  classical
  let k : Type := qbar
  let θ := algebraMap ℚ k
  let α := Spec.algebraMap ℚ k
  let q := coeffProj θ (Fin 4)
  let W := pullback i q
  let a : W ⟶ Y := pullback.fst i q
  let j : W ⟶ Proj (homogeneousSubmodule (Fin 4) k) := pullback.snd i q
  let π := j ≫ projection k 4
  have sq : IsPullback a π (i ≫ projection ℚ 4) α :=
    (IsPullback.of_hasPullback i q).paste_vert (proj_map_isPullback (Fin 4) θ)
  have : IsIntegral W := GeometricallyIntegral.geometrically_isIntegral _ _ _ sq
  have : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (pullback.snd i q))
  have : IsIntegralHom α := IsIntegralHom.SpecMap_iff.mpr
    (algebraMap_isIntegral_iff.mpr inferInstance)
  have : Surjective α := ⟨fun t ↦ ⟨IsLocalRing.closedPoint k, Subsingleton.elim _ t⟩⟩
  have : IsIntegralHom a := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Surjective a := MorphismProperty.of_isPullback sq.flip inferInstance
  have hdW := (dim_eq_of_integral_surjective a).trans hd
  let : AbcDConjecture.AlgebraicGeometry.IsProjective (projection k 4) :=
    ⟨model_projective k 4⟩
  let F := W.functionField
  let η := genericPoint W
  let : Nonempty (⊤ : W.Opens) := ⟨⟨η, trivial⟩⟩
  let : Algebra k F :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ W.germToFunctionField ⊤).hom.toAlgebra
  let : IsCurve k F := Plane.isCurve_of_projective_dim_one π
    (AbcDConjecture.AlgebraicGeometry.IsProjective.comp_isClosedImmersion j
      (projection k 4)).embedding hdW
  have hjq : j ≫ q = a ≫ i := (pullback.condition (f := i) (g := q)).symm
  have hη : q (j η) ∉ coordinateBoundary ℚ 4 ∪ subsumLocus ℚ 4 := by
    intro h
    apply ho
    rintro _ ⟨p, rfl⟩
    obtain ⟨s, rfl⟩ := a.surjective p
    have hclosed := (proper_boundary_union ℚ 4 (by decide)).1
    exact ((genericPoint_spec W).specializes (Set.mem_univ s)).mem_closed
      (hclosed.preimage (a ≫ i).continuous)
      (show (a ≫ i) η ∈ _ by rw [← hjq]; exact h)
  let l : Fin 4 := 0
  let G := homogeneousSubmodule (Fin 4) k
  let U := coordinateOpen k l
  let V := j ⁻¹ᵁ U
  have hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen G _ (isHomogeneous_X k l) Nat.one_pos
  have hV : IsAffineOpen V := hU.preimage j
  have hηU : j η ∈ U := by
    have hX : q (j η) ∉ ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin 4) ℚ)
        {X l} := by
      intro hz
      apply hη
      left
      let p : ProjectiveSpectrum (homogeneousSubmodule (Fin 4) ℚ) := q (j η)
      change p ∈ ProjectiveSpectrum.zeroLocus _ {∏ r : Fin 5, zeroSumCoord ℚ 4 r}
      change p ∈ ProjectiveSpectrum.zeroLocus _ {X l} at hz
      rw [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hz ⊢
      exact Ideal.prod_mem p.asHomogeneousIdeal.toIdeal (Finset.mem_univ l.succ)
        (by rw [zeroSumCoord_succ]; exact hz)
    have hqX := ProjCoefficientChange.preimage_zeroLocus θ (X l)
    rw [MvPolynomial.map_X] at hqX
    change j η ∉ q ⁻¹' ProjectiveSpectrum.zeroLocus _ {X l} at hX
    rw [hqX] at hX
    let p : ProjectiveSpectrum G := j η
    change p ∉ ProjectiveSpectrum.zeroLocus G {X l} at hX
    change p ∈ (ProjectiveSpectrum.basicOpen G (X l) : Set (ProjectiveSpectrum G))
    rwa [ProjectiveSpectrum.basicOpen_eq_zeroLocus_compl]
  let : Nonempty V := ⟨⟨η, hηU⟩⟩
  let B := CommRingCat.of (coordinateChart k l)
  let A := Γ(W, V)
  let g : A ⟶ F := W.germToFunctionField V
  let β : B ⟶ Γ(Proj G, U) := Proj.awayToSection G (X l)
  let b : B ⟶ A := β ≫ j.app U
  let m : B ⟶ F := b ≫ g
  have : IsIso β := (Proj.basicOpenIsoAway G (X l) (isHomogeneous_X k l) Nat.one_pos).isIso_hom
  have hb : Function.Surjective b := (j.app_surjective U hU).comp
    (ConcreteCategory.bijective_of_isIso β).surjective
  have hbSpec : Spec.map b ≫ chartInclusion k l = hV.fromSpec ≫ j := by
    have hβ : Spec.map β ≫ chartInclusion k l = hU.fromSpec := by
      have : IsIso U.toSpecΓ := hU.isoSpec.isIso_hom
      apply (cancel_epi U.toSpecΓ).mp
      rw [IsAffineOpen.toSpecΓ_fromSpec, ← Category.assoc]
      let e := Proj.basicOpenIsoSpec G (X l) (isHomogeneous_X k l) Nat.one_pos
      change e.hom ≫ chartInclusion k l = U.ι
      have hei : e.inv ≫ U.ι = chartInclusion k l := Proj.basicOpenIsoSpec_inv_ι ..
      rw [← hei, e.hom_inv_id_assoc]
    change Spec.map (β ≫ j.app U) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, hβ, j.app_eq_appLE]
    exact hU.SpecMap_appLE_fromSpec j hV le_rfl
  have hmSpec : Spec.map m ≫ chartInclusion k l = W.fromSpecStalk η ≫ j := by
    -- The generic point factors through the chosen chart.
    change Spec.map (b ≫ g) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, hbSpec, ← Category.assoc]
    have hgSpec : Spec.map g ≫ hV.fromSpec = W.fromSpecStalk η :=
      hV.fromSpecStalk_eq_fromSpecStalk hηU
    rw [hgSpec]
  let c : CommRingCat.of k ⟶ B := CommRingCat.ofHom (chartC k l)
  have hc : c ≫ m = CommRingCat.ofHom (algebraMap k F) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← chartInclusion_projection, ← Category.assoc, hmSpec, Category.assoc]
    exact Plane.generic_to_base π
  let v : Fin 4 → F := fun r ↦ m (chartRatio k l r)
  have hvl : v l = 1 := by
    have he : chartRatio k l l = 1 := by
      apply HomogeneousLocalization.val_injective
      simp only [chartRatio, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_one,
        Localization.mk_eq_mk', IsLocalization.mk'_self]
    simp only [v, he, map_one]
  have hvln : v l ≠ 0 := hvl.trans_ne one_ne_zero
  have hmEval : m.hom = coordinateEval (algebraMap k F) v l hvln.isUnit := by
    apply chartRing_ext
    · intro t
      rw [coordinateEval_C]
      exact ConcreteCategory.congr_hom hc t
    · intro r
      simpa only [hvl, mul_one] using
        (coordinateEval_chartRatio (algebraMap k F) v l r hvln.isUnit).symm
  have hgeneric : W.fromSpecStalk η ≫ j ≫ q =
      coordinatePoint ((algebraMap k F).comp θ) v l hvln.isUnit := by
    rw [← Category.assoc, ← hmSpec, show Spec.map m ≫ chartInclusion k l =
        coordinatePoint (algebraMap k F) v l hvln.isUnit by
          unfold coordinatePoint
          congr 2
          exact CommRingCat.hom_ext hmEval]
    exact coordinatePoint_comp_projMap θ (algebraMap k F) v l hvln.isUnit
  have hvanish {d : ℕ} {f : MvPolynomial (Fin 4) ℚ} (hf : f.IsHomogeneous d) :
      q (j η) ∈ ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin 4) ℚ) {f} ↔
        eval₂Hom ((algebraMap k F).comp θ) v f = 0 := by
    have he := congrArg (fun p : Spec F ⟶ Proj (homogeneousSubmodule (Fin 4) ℚ) ↦
      p (IsLocalRing.closedPoint F)) hgeneric
    change q (j (W.fromSpecStalk η (IsLocalRing.closedPoint F))) = _ at he
    rw [Scheme.fromSpecStalk_closedPoint] at he
    rw [he, coordinatePoint_mem_zeroLocus_iff _ _ _ _ _ hf]
    change _ ∈ IsLocalRing.maximalIdeal F ↔ _
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  let u : Fin 5 → F := Fin.cases (-∑ r, v r) v
  have huSum : ∑ r, u r = 0 := by simp [u, Fin.sum_univ_succ]
  have huCoord (r : Fin 5) :
      eval₂Hom ((algebraMap k F).comp θ) v (zeroSumCoord ℚ 4 r) = u r := by
    refine Fin.cases ?_ (fun t ↦ ?_) r
    · simp [u]
    · simp [u]
  have huHom (r : Fin 5) : (zeroSumCoord ℚ 4 r).IsHomogeneous 1 := by
    refine Fin.cases ?_ (fun t ↦ ?_) r
    · rw [zeroSumCoord_zero]
      exact (IsHomogeneous.sum _ _ _ fun t _ ↦ isHomogeneous_X ℚ t).neg
    · exact isHomogeneous_X ℚ t
  have huNe (r : Fin 5) : u r ≠ 0 := by
    intro hz
    apply hη
    left
    have hprod := IsHomogeneous.prod Finset.univ (zeroSumCoord ℚ 4) (fun _ ↦ 1)
      (fun t _ ↦ huHom t)
    exact (hvanish hprod).2 (by
      simp only [map_prod, huCoord]
      exact Finset.prod_eq_zero (Finset.mem_univ r) hz)
  have huSub : NoVanishingSubsum Finset.univ u := by
    intro I hI hproper hz
    have hlo : 1 ≤ I.card := Finset.card_pos.mpr hI
    have hhi : I.card < 5 := by simpa using Finset.card_lt_card hproper
    by_cases hm : 2 ≤ I.card ∧ I.card < 4
    · apply hη
      right
      refine ⟨I, hm.1, hm.2, (hvanish (IsHomogeneous.sum I _ _ fun r _ ↦ huHom r)).2 ?_⟩
      simpa only [map_sum, huCoord] using hz
    · by_cases h1 : I.card = 1
      · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp h1
        exact huNe r (by simpa using hz)
      · have he : (Iᶜ : Finset (Fin 5)).card = 1 := by
          rw [Finset.card_compl, Fintype.card_fin]
          omega
        have hz' : ∑ r ∈ Iᶜ, u r = 0 := by
          have hh := Finset.sum_add_sum_compl I u
          rw [hz, huSum, zero_add] at hh
          exact hh
        obtain ⟨r, hr⟩ := Finset.card_eq_one.mp he
        exact huNe r (by rwa [hr, Finset.sum_singleton] at hz')
  let y : Fin 5 → F := fun r ↦ u r / u 0
  have hy0 : y 0 = 1 := div_self (huNe 0)
  have hyNe (r : Fin 5) : y r ≠ 0 := div_ne_zero (huNe r) (huNe 0)
  have hySum : ∑ r, y r = 0 := by simp only [y, ← Finset.sum_div, huSum, zero_div]
  have hySub : NoVanishingSubsum Finset.univ y := by
    intro I hn hp
    rw [show (∑ r ∈ I, y r) = (∑ r ∈ I, u r) / u 0 from (Finset.sum_div ..).symm]
    exact div_ne_zero (huSub I hn hp) (huNe 0)
  have hyGen : IntermediateField.adjoin k (Set.range y) = ⊤ := by
    let E := IntermediateField.adjoin k (Set.range y)
    have hE (r : Fin 5) : y r ∈ E := IntermediateField.subset_adjoin k _ (Set.mem_range_self r)
    have hvE (r : Fin 4) : v r ∈ E := by
      have h : y r.succ / y l.succ = v r := by
        change (v r / u 0) / (v l / u 0) = v r
        rw [div_div_div_cancel_right₀ (huNe 0), hvl, div_one]
      exact h ▸ E.div_mem (hE r.succ) (hE l.succ)
    obtain ⟨e, heC, heX⟩ := projective_chart k (Fin 4) l
    have hmE (r : B) : m r ∈ E := by
      obtain ⟨p, rfl⟩ := e.surjective r
      induction p using MvPolynomial.induction_on with
      | C t =>
        rw [heC]
        exact (ConcreteCategory.congr_hom hc t).symm ▸ E.algebraMap_mem t
      | add p t hp ht => simpa only [map_add] using E.add_mem hp ht
      | mul_X p t hp =>
        rw [map_mul, map_mul, heX]
        exact E.mul_mem hp (hvE t.val)
    have hFE (r : A) : g r ∈ E := by
      obtain ⟨s, rfl⟩ := hb r
      exact hmE s
    let : IsFractionRing A F := functionField_isFractionRing_of_isAffineOpen W V hV
    apply eq_top_iff.mpr
    intro f _
    obtain ⟨r, s, _, rfl⟩ := IsFractionRing.div_surjective (A := A) f
    exact E.div_mem (hFE r) (hFE s)
  obtain ⟨T, hT, hslope⟩ := five_slope y hy0 hyNe hySum hySub hyGen
  obtain ⟨C, hC⟩ := curve_transfer y hyNe hyGen T hT
    (Remarks.Fermat.degree_lineDiv_pos_of_normalized hy0 hyGen) hslope ε hε
  refine ⟨C, ?_⟩
  intro x hx p hp
  let Xq : Fin 5 → ℚ := fun r ↦ x r
  have hxNe (r : Fin 5) : Xq r ≠ 0 := Int.cast_ne_zero.mpr (hx.1 r (Finset.mem_univ r))
  let w : Fin 4 → k := fun r ↦ θ (Xq r.succ)
  have hwl : w l ≠ 0 := (map_ne_zero θ).mpr (hxNe l.succ)
  let pk := fieldCoordinatePoint w l hwl
  obtain ⟨pY, hpY⟩ := AbcDConjecture.AlgebraicGeometry.IsClosedImmersion.exists_lift_of_reduced
    p.val i (by
      rintro _ ⟨t, rfl⟩
      rwa [Subsingleton.elim t (IsLocalRing.closedPoint ℚ)])
  have hpk : pk.val ≫ q = α ≫ p.val := by
    change coordinatePoint (RingHom.id k) w l hwl.isUnit ≫ q =
      α ≫ coordinatePoint (RingHom.id ℚ) (fun r : Fin 4 ↦ Xq r.succ) l (hxNe l.succ).isUnit
    rw [coordinatePoint_comp_projMap, coordinatePoint_precomp θ]
    rfl
  let pW : Spec (.of k) ⟶ W := pullback.lift (α ≫ pY) pk.val (by
    rw [Category.assoc, hpY, hpk])
  have hpW : pW ≫ j = pk.val := pullback.lift_snd _ _ _
  have hr : Set.range pW ⊆ Set.range hV.fromSpec := by
    rintro _ ⟨t, rfl⟩
    rw [hV.range_fromSpec]
    change (pW ≫ j) t ∈ U
    rw [hpW]
    exact fieldCoordinatePoint_preimage w l hwl trivial
  let f := IsOpenImmersion.lift hV.fromSpec pW hr
  let e : A ⟶ CommRingCat.of k := Spec.preimage f
  have heSpec : Spec.map e ≫ hV.fromSpec = pW := by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  let eB := coordinateEval (RingHom.id k) w l hwl.isUnit
  have heB : b ≫ e = CommRingCat.ofHom eB := by
    apply Spec.map_injective
    apply (cancel_mono (chartInclusion k l)).mp
    rw [Spec.map_comp, Category.assoc, hbSpec, ← Category.assoc, heSpec, hpW]
    rfl
  let : Algebra k A := (c ≫ b).hom.toAlgebra
  let gA : A →ₐ[k] F := { g.hom with
    commutes' := fun t ↦ ConcreteCategory.congr_hom hc t }
  let eA : A →ₐ[k] k := { e.hom with
    commutes' := fun t ↦ by
      change (b ≫ e) (c t) = t
      rw [heB]
      exact coordinateEval_C _ w l hwl.isUnit t }
  let : IsFractionRing A F := functionField_isFractionRing_of_isAffineOpen W V hV
  obtain ⟨Q, hQ⟩ := exists_extends gA (IsFractionRing.injective A F) eA
  let uA : Fin 5 → A := Fin.cases (-∑ r : Fin 4, b (chartRatio k l r))
    (fun r ↦ b (chartRatio k l r))
  have hgA (r : Fin 5) : gA (uA r) = u r := by
    refine Fin.cases ?_ (fun t ↦ rfl) r
    change gA (-∑ t : Fin 4, b (chartRatio k l t)) = -∑ t, v t
    simp only [map_neg, map_sum]
    rfl
  have hes (r : Fin 4) : e (b (chartRatio k l r)) = θ (Xq r.succ / Xq l.succ) := by
    change (b ≫ e) (chartRatio k l r) = _
    rw [heB, map_div₀]
    exact (eq_div_iff hwl).mpr (coordinateEval_chartRatio _ w l r hwl.isUnit)
  have hxSum : ∑ r, Xq r = 0 := by
    change (∑ r, (x r : ℚ)) = 0
    exact_mod_cast hx.2.1
  have hx0 : -(∑ r : Fin 4, Xq r.succ) = Xq 0 :=
    (eq_neg_of_add_eq_zero_left (by simpa only [Fin.sum_univ_succ] using hxSum)).symm
  have heA (r : Fin 5) : eA (uA r) = θ (Xq r / Xq l.succ) := by
    refine Fin.cases ?_ (fun t ↦ hes t) r
    change e (-∑ t : Fin 4, b (chartRatio k l t)) = _
    rw [map_neg, map_sum]
    simp_rw [hes]
    rw [← map_sum, ← map_neg, ← Finset.sum_div, ← neg_div, hx0]
  have hres_u (r : Fin 5) : Q.Reg (u r) ∧ Q.res (u r) = θ (Xq r / Xq l.succ) := by
    simpa only [hgA, heA] using hQ (uA r)
  let : PlaceTheory.{0, 0} k := FunctionField.placeTheory
  have hQ0 : Q.ord (u 0) ≤ 0 := by
    apply le_of_eq
    apply (Q.res_ne_zero_iff.mp _).2
    rw [(hres_u 0).2]
    exact (map_ne_zero θ).mpr (div_ne_zero (hxNe 0) (hxNe l.succ))
  apply hC Q x hx
  intro r
  change Q.res (u r / u 0) = θ (Xq r / Xq 0)
  rw [Q.res_div (hres_u r).1 hQ0, (hres_u r).2, (hres_u 0).2, ← map_div₀,
    div_div_div_cancel_right₀ (hxNe l.succ)]

end AbcDConjecture.Extended
