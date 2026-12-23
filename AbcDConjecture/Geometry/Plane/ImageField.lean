/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Identities.RootCount
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Nullstellensatz
import AbcDConjecture.Geometry.Plane.Image.Kernel
import AbcDConjecture.Transcendence.Basic
import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Normalized equation and field of a polynomial image -/

public section

open AbcDConjecture.Vojta.Unbounded.Four
open AbcDConjecture.Transcendence (qbar)

namespace AbcDConjecture.Plane

private theorem away_ratio {K L : Type*} [Field K] [Field L] [Algebra K L]
    (a b : Polynomial K) (g : Polynomial K →ₐ[K] L) (hb : g b ≠ 0) :
    (IsLocalization.Away.liftAlgHom b (isUnit_iff_ne_zero.mpr hb) : Localization.Away b →ₐ[K] L)
        (algebraMap (Polynomial K) (Localization.Away b) a *
          IsLocalization.Away.invSelf b) = g a / g b := by
  let l : Localization.Away b →ₐ[K] L :=
    IsLocalization.Away.liftAlgHom b (isUnit_iff_ne_zero.mpr hb)
  have hinv := congrArg l (IsLocalization.Away.mul_invSelf (S := Localization.Away b) b)
  simp only [map_mul, map_one, l, IsLocalization.Away.coe_liftAlgHom,
    IsLocalization.Away.lift_eq] at hinv
  change l _ = _
  rw [map_mul, (eq_div_iff hb)]
  have ha : l (algebraMap (Polynomial K) (Localization.Away b) a) = g a :=
    IsLocalization.Away.lift_eq b (isUnit_iff_ne_zero.mpr hb) a
  rw [ha, mul_assoc, mul_comm (l _)]
  exact congrArg (g a * ·) hinv |>.trans (mul_one _)

/-- Specialize a bivariate equation for polynomial ratios using the localization in which the
common denominator is inverted. -/
private theorem specialize_ratio_equation {K : Type*} [Field K] (a : Fin 2 → Polynomial K)
    {b : Polynomial K} {t : K} (ht : b.eval t ≠ 0) (p : MvPolynomial (Fin 2) K)
    (hp : MvPolynomial.aeval (fun i => algebraMap (Polynomial K) (RatFunc K) (a i) /
      algebraMap (Polynomial K) (RatFunc K) b) p = 0) :
    MvPolynomial.eval (fun i => (a i).eval t / b.eval t) p = 0 := by
  let S := Localization.Away b
  let f := IsScalarTower.toAlgHom K (Polynomial K) (RatFunc K)
  have hf : f b ≠ 0 := RatFunc.algebraMap_ne_zero (by rintro rfl; simp at ht)
  let e : S →ₐ[K] RatFunc K := IsLocalization.Away.liftAlgHom b (isUnit_iff_ne_zero.mpr hf)
  let g : S →ₐ[K] K := IsLocalization.Away.liftAlgHom b
    (f := Polynomial.aeval t) (isUnit_iff_ne_zero.mpr (by simpa using ht))
  let z (i : Fin 2) : S := algebraMap (Polynomial K) S (a i) * IsLocalization.Away.invSelf b
  have he : Function.Injective e := by
    change Function.Injective e.toRingHom
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers b) e.toRingHom]
    intro u v
    change _ = _ ↔ e _ = e _
    simp only [e, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
    refine ⟨?_, fun h => congrArg (algebraMap (Polynomial K) S) (RatFunc.algebraMap_injective K h)⟩
    intro h
    simpa only [e, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq] using
      congrArg e h
  have hfe : e.comp (MvPolynomial.aeval z) = MvPolynomial.aeval (fun i =>
      algebraMap (Polynomial K) (RatFunc K) (a i) / algebraMap (Polynomial K) (RatFunc K) b) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact away_ratio (a i) b f hf
  have hge : g.comp (MvPolynomial.aeval z) = MvPolynomial.aeval (fun i =>
      (a i).eval t / b.eval t) := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval] using
      away_ratio (a i) b (Polynomial.aeval t) (by simpa using ht)
  have hzero : MvPolynomial.aeval z p = 0 := he <| by
    rw [← AlgHom.comp_apply, hfe, hp, map_zero]
  rw [← MvPolynomial.aeval_eq_eval, ← hge, AlgHom.comp_apply, hzero, map_zero]

private theorem field_of_eval_kernel {K L : Type*} [Field K] [Field L] [Algebra K L]
    {σ : Type*} (y : σ → L) (I : Ideal (MvPolynomial σ K)) (F : Type*) [Field F]
    [Algebra K F] [Algebra (MvPolynomial σ K ⧸ I) F] [IsFractionRing (MvPolynomial σ K ⧸ I) F]
    [IsScalarTower K (MvPolynomial σ K ⧸ I) F]
    (hI : RingHom.ker (MvPolynomial.aeval y).toRingHom = I) :
    ∃ e : F →ₐ[K] L,
      (∀ i, e (algebraMap (MvPolynomial σ K ⧸ I) F
        (Ideal.Quotient.mk I (MvPolynomial.X i))) = y i) ∧
      e.fieldRange = IntermediateField.adjoin K (Set.range y) := by
  have hkill (q : MvPolynomial σ K) (hq : q ∈ I) : MvPolynomial.aeval y q = 0 :=
    RingHom.mem_ker.mp (hI.symm ▸ hq)
  let g : (MvPolynomial σ K ⧸ I) →ₐ[K] L := Ideal.Quotient.liftₐ I (MvPolynomial.aeval y) hkill
  have hg : Function.Injective g := (Ideal.injective_lift_iff hkill).mpr hI
  let e : F →ₐ[K] L := IsFractionRing.liftAlgHom hg
  have he (a : MvPolynomial σ K ⧸ I) : e (algebraMap (MvPolynomial σ K ⧸ I) F a) = g a :=
    IsFractionRing.lift_algebraMap hg a
  have hrange : g.range = Algebra.adjoin K (Set.range y) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    have hgcomp := Ideal.Quotient.liftₐ_comp I (MvPolynomial.aeval y) hkill
    apply SetLike.coe_injective
    change Set.range g = Set.range (MvPolynomial.aeval y)
    rw [← hgcomp]
    exact ((Ideal.Quotient.mkₐ_surjective K I).range_comp g).symm
  refine ⟨e, fun i => ?_, IsFractionRing.liftAlgHom_fieldRange_eq_of_range_eq hg hrange⟩
  rw [he]
  exact MvPolynomial.aeval_X y i

/-- Evaluation of the two chart ratios has principal kernel with the normalized equation
as generator, and embeds the fraction field of the image as the ratio field. -/
theorem image_field (x : Fin 4 → Polynomial qbar)
    (h : IsNonconstantPolynomialRelation x) :
    let f := algebraMap (Polynomial qbar) (RatFunc qbar)
    let y := fun i : Fin 2 ↦ f (x i.succ.castSucc) / f (x 0)
    ∃ s : Curve, MvPolynomial.vanishingIdeal qbar {y} = s.ideal ∧
      ∃ e : s.Fn →ₐ[qbar] RatFunc qbar,
        (∀ i, e (s.χ i) = y i) ∧ e.fieldRange = IntermediateField.adjoin qbar (Set.range y) := by
  classical
  intro f y
  obtain ⟨hne, hsum, _, hprop⟩ := h
  have h0 : f (x 0) ≠ 0 := RatFunc.algebraMap_ne_zero (hne 0)
  have hsum' : x 0 + (x 1 + (x 2 + x 3)) = 0 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
    exact hsum
  have hy : ∃ i, ¬ ∃ c, y i = RatFunc.C c := by
    by_contra! hn
    obtain ⟨c₁, hc₁⟩ := hn 0
    obtain ⟨c₂, hc₂⟩ := hn 1
    have hscalar (i : Fin 2) (c : qbar) (hc : y i = RatFunc.C c) :
        x i.succ.castSucc = Polynomial.C c * x 0 := by
      apply RatFunc.algebraMap_injective qbar
      simpa only [map_mul, RatFunc.algebraMap_C] using (div_eq_iff h0).mp hc
    have hx₁ : x 1 = Polynomial.C c₁ * x 0 := hscalar 0 c₁ hc₁
    have hx₂ : x 2 = Polynomial.C c₂ * x 0 := hscalar 1 c₂ hc₂
    apply hprop
    refine ⟨x 0, ?_⟩
    intro i
    fin_cases i
    · exact ⟨1, by simp⟩
    · exact ⟨c₁, hx₁⟩
    · exact ⟨c₂, hx₂⟩
    · refine ⟨-(1 + c₁ + c₂), ?_⟩
      change x 3 = Polynomial.C (-(1 + c₁ + c₂)) * x 0
      simp only [map_neg, map_add, map_one]
      linear_combination hsum' - hx₁ - hx₂
  obtain ⟨p, hp, hk⟩ := ratFunc_pair_kernel y hy
  let c := MonomialOrder.lex.leadingCoeff p
  have hc : c ≠ 0 := MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hp.ne_zero
  let P : Poly := MvPolynomial.C c⁻¹ * p
  have hassoc : Associated p P := associated_unit_mul_right _ _
    ((isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).map MvPolynomial.C)
  have hkP : RingHom.ker (MvPolynomial.aeval y).toRingHom = Ideal.span {P} :=
    hk.trans (Ideal.span_singleton_eq_span_singleton.mpr hassoc)
  have hPy : MvPolynomial.aeval y P = 0 :=
    RingHom.mem_ker.mp (hkP.symm ▸ Ideal.subset_span (Set.mem_singleton P))
  have hprod : (∏ i, x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hne i
  obtain ⟨t, ht⟩ : ∃ t : qbar, (∏ i, x i).eval t ≠ 0 := by
    by_contra! hzero
    exact hprod (Polynomial.zero_of_eval_zero _ hzero)
  have ht' (i : Fin 4) : (x i).eval t ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (by simpa only [Polynomial.eval_prod] using ht) i (Finset.mem_univ i)
  let w (i : Fin 2) := (x i.succ.castSucc).eval t / (x 0).eval t
  have hPw : MvPolynomial.eval w P = 0 :=
    specialize_ratio_equation (fun i => x i.succ.castSucc) (ht' 0) P hPy
  have hlast : -1 - w 0 - w 1 = (x 3).eval t / (x 0).eval t := by
    have htSum := congrArg (Polynomial.evalRingHom t) hsum'
    simp only [map_add, map_zero, Polynomial.coe_evalRingHom] at htSum
    change -1 - (x 1).eval t / (x 0).eval t - (x 2).eval t / (x 0).eval t = _
    field_simp [ht' 0]
    linear_combination -htSum
  have hw : U w := by
    intro i
    fin_cases i
    · exact one_ne_zero
    · exact div_ne_zero (ht' 1) (ht' 0)
    · exact div_ne_zero (ht' 2) (ht' 0)
    · change -1 - w 0 - w 1 ≠ 0
      rw [hlast]
      exact div_ne_zero (ht' 3) (ht' 0)
  let s : Curve := ⟨P, hassoc.irreducible hp, by
    rw [show P = MvPolynomial.C c⁻¹ * p from rfl, MonomialOrder.leadingCoeff_mul,
      MonomialOrder.leadingCoeff_C]
    exact inv_mul_cancel₀ hc, ⟨w, hw, hPw⟩⟩
  have hks : RingHom.ker (MvPolynomial.aeval y).toRingHom = s.ideal := hkP
  refine ⟨s, ?_, ?_⟩
  · rw [← hks]
    ext q
    exact MvPolynomial.mem_vanishingIdeal_singleton_iff y q
  · let : Algebra s.CoordRing s.Fn := Curve.instCoordRingAlgebraFn s
    let : IsFractionRing s.CoordRing s.Fn := Curve.instIsFractionRingFn s
    exact field_of_eval_kernel y s.ideal s.Fn hks

end AbcDConjecture.Plane
