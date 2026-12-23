/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.FourTermImage
public import AbcDConjecture.Identities.RootCount
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import AbcDConjecture.Geometry.Plane.Descent.PolynomialTuple
import AbcDConjecture.Geometry.Plane.PolynomialHeight
import AbcDConjecture.Images.Conjugation
import AbcDConjecture.Images.FixedParameter
import AbcDConjecture.Images.IntegralRepresentative
import AbcDConjecture.Transcendence.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CoordinateRing
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CurveField
import AbcDConjecture.Vojta.Unbounded.Four.Plane.Degree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring.Basic

/-! # Remark 6.2: integral birational parametrizations of rational genus-zero curves -/

namespace AbcDConjecture.Images

open Transcendence (qbar)
open Vojta.Unbounded.Four
open Polynomial
open scoped IntermediateField

/-- Recover the image ideal, plane degree, and boundary count from a polynomial representative
of the generic chart. -/
private lemma chart_of_polynomials (s : Curve) {t : s.Fn}
    (ht : Nonconstant qbar t) (hgen : qbar⟮t⟯ = ⊤)
    (e : RatFunc qbar ≃ₐ[qbar] s.Fn)
    (he : ∀ p : Polynomial qbar, e (algebraMap _ _ p) = aeval t p)
    (x : Fin 4 → Polynomial ℤ) (c : s.Fn) (hc : c ≠ 0)
    (hrep : ∀ i, aeval t ((x i).map (Int.castRingHom qbar)) = c * s.f i)
    (hroot : ∀ a : qbar, ∃ i, ((x i).map (Int.castRingHom qbar)).eval a ≠ 0) :
    let y := fun i ↦ (x i).map (Int.castRingHom qbar)
    IsNonconstantPolynomialRelation y ∧ fourTermImageIdeal y = s.ideal ∧
      maxCoordinateDegree x = s.m ∧ geometricRootCount y = s.r := by
  intro y
  let F := algebraMap (Polynomial qbar) (RatFunc qbar)
  have heval : Function.Injective (aeval (R := qbar) t) := by
    intro p q h
    apply RatFunc.algebraMap_injective qbar
    apply e.injective
    rwa [he, he]
  have hrep' (i : Fin 4) : aeval t (y i) = c * s.f i := hrep i
  have hn (i : Fin 4) : y i ≠ 0 := fun h ↦
    mul_ne_zero hc (s.f_ne_zero i) ((hrep' i).symm.trans (by simp [h]))
  have h0 : aeval t (y 0) = c := by simpa [Curve.f, coords] using hrep' 0
  have hsum : ∑ i, s.f i = 0 := by
    rw [Fin.sum_univ_four]
    change 1 + s.χ 0 + s.χ 1 + (-1 - s.χ 0 - s.χ 1) = 0
    ring
  have hsum_zero : (∑ i, y i) = 0 := by
    apply heval
    rw [map_sum, map_zero]
    simp_rw [hrep']
    rw [← Finset.mul_sum, hsum, mul_zero]
  have hrel : IsNonconstantPolynomialRelation y := by
    refine ⟨hn, hsum_zero, hroot, ?_⟩
    rintro ⟨p, hp⟩
    choose a ha using hp
    have hformula (i : Fin 4) : c * s.f i = algebraMap qbar s.Fn (a i) * aeval t p := by
      rw [← hrep' i, ha i, map_mul, aeval_C]
    have hfirst : c = algebraMap qbar s.Fn (a 0) * aeval t p := by
      rw [← h0, ha 0, map_mul, aeval_C]
    have hpn : aeval t p ≠ 0 := fun hz ↦ hc (by simp [hfirst, hz])
    have hmem (i : Fin 4) : s.f i ∈ (⊥ : IntermediateField qbar s.Fn) := by
      have hfi : algebraMap qbar s.Fn (a 0) * s.f i = algebraMap qbar s.Fn (a i) := by
        apply mul_right_cancel₀ hpn
        rw [mul_right_comm, ← hfirst, hformula]
      have hna : algebraMap qbar s.Fn (a 0) ≠ 0 := fun hz ↦ hc (by simp [hfirst, hz])
      exact IntermediateField.mem_bot.mpr ⟨a i / a 0, by
        rw [map_div₀, div_eq_iff hna, mul_comm]; exact hfi.symm⟩
    have hb : (⊥ : IntermediateField qbar s.Fn) = ⊤ := s.eq_top _ (by
      intro i
      fin_cases i
      · exact hmem 1
      · exact hmem 2)
    exact ht (IntermediateField.mem_bot.mp (hb.symm ▸ IntermediateField.mem_top))
  refine ⟨hrel, ?_, ?_⟩
  · let w (i : Fin 2) := F (y i.succ.castSucc) / F (y 0)
    have hw : e ∘ w = s.χ := by
      funext i
      change e (F (y i.succ.castSucc) / F (y 0)) = s.χ i
      rw [map_div₀, he, he, hrep', h0, mul_div_cancel_left₀ _ hc]
      fin_cases i <;> rfl
    ext p
    change p ∈ MvPolynomial.vanishingIdeal qbar {w} ↔ p ∈ Ideal.span {s.poly}
    have hm : e.toAlgHom (MvPolynomial.aeval w p) = MvPolynomial.aeval (e ∘ w) p :=
      MvPolynomial.comp_aeval_apply w e.toAlgHom p
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, Ideal.mem_span_singleton, ← s.aeval_ker,
      ← hw, ← hm]
    exact (map_eq_zero_iff e.toAlgHom e.injective).symm
  · let : DivisorTheory.{0, 0} qbar := FunctionField.divisorTheory
    have hs := Plane.degree_marks_scale (K := qbar) s.f s.f_ne_zero hc
    obtain ⟨hd, hr⟩ := Plane.polynomial_height t ht hgen y hn hroot
    rw [funext hrep', hs.1, s.deg_lineDiv, Nat.cast_inj] at hd
    rw [funext hrep', hs.2] at hr
    have hmap : maxCoordinateDegree y = maxCoordinateDegree x := by
      have hi : Function.Injective (Int.castRingHom qbar) := Int.cast_injective
      simp [maxCoordinateDegree, y, natDegree_map_eq_of_injective hi]
    exact ⟨hmap.symm.trans hd.symm, hr.symm⟩

/-- The genus-zero curves in §6 Remark 6.2 with infinitely many rational points admit
integral polynomial parametrizations with the exact geometric degree and marked count. -/
public theorem exists_integral_chart (s : Curve) (hg : s.g = 0)
    (hinf : {x ∈ locus s.poly | ∀ i, coords x i ∈ (⊥ : IntermediateField ℚ qbar)}.Infinite) :
    ∃ x : Fin 4 → Polynomial ℤ,
      let y := fun i ↦ (x i).map (Int.castRingHom qbar)
      IsNonconstantPolynomialRelation y ∧ fourTermImageIdeal y = s.ideal ∧
        maxCoordinateDegree x = s.m ∧ geometricRootCount y = s.r := by
  obtain ⟨t, ht, hgen, hfixed⟩ := exists_fixed_parameter s hg hinf
  let e : RatFunc qbar ≃ₐ[qbar] s.Fn := (RatFunc.algEquivOfTranscendental t ht.transcendental).trans
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
  have he (p : Polynomial qbar) : e (algebraMap _ _ p) = aeval t p := by
    simp only [e, AlgEquiv.trans_apply, RatFunc.algEquivOfTranscendental_algebraMap,
      IntermediateField.equivOfEq_apply]
    exact (aeval_algHom_apply qbar⟮t⟯.val (IntermediateField.AdjoinSimple.gen qbar t) p).symm
  obtain ⟨p, c, hc, hp, hroot, hpc⟩ := Plane.rational_tuple_polynomials
    (fun i ↦ e.symm (s.f i)) (fun i ↦ (_root_.map_ne_zero e.symm).mpr (s.f_ne_zero i))
  have hp_eval (i : Fin 4) : aeval t (p i) = e c * s.f i := by
    simpa only [he, map_mul, e.apply_symm_apply] using congrArg e (hpc i)
  have hzero : aeval t (p 0) = e c := by simpa [Curve.f, coords] using hp_eval 0
  -- A scalar lift fixes both the parameter and the generic coordinates, so conjugation
  -- preserves all projective ratios of the polynomial tuple.
  have hconj (σ : qbar ≃ₐ[ℚ] qbar) (i : Fin 4) :
      (p i).map (σ : qbar →+* qbar) * p 0 = p i * (p 0).map (σ : qbar →+* qbar) := by
    obtain ⟨u, hu, hχ⟩ := exists_scalar_lift s hinf σ
    have ht' := hfixed σ u hu hχ
    have hf (j : Fin 4) : u (s.f j) = s.f j := by
      rw [Curve.f, map_coords, show u ∘ s.χ = s.χ from funext hχ]
    have heval_map (q : Polynomial qbar) :
        aeval t (q.map (σ : qbar →+* qbar)) = u (aeval t q) := by
      rw [aeval_def, aeval_def, eval₂_map]
      change _ = u.toRingHom (q.eval₂ (algebraMap qbar s.Fn) t)
      rw [hom_eval₂ q (algebraMap qbar s.Fn) u.toRingHom t, show u.toRingHom t = t from ht']
      congr 1
      exact RingHom.ext fun b ↦ (hu b).symm
    apply RatFunc.algebraMap_injective qbar
    apply e.injective
    rw [he, he, map_mul, map_mul, heval_map, heval_map, hp_eval i, hzero, map_mul, hf]
    ac_rfl
  obtain ⟨x, k, hk, hx⟩ := exists_integral_representative p 0 (hp 0) hroot hconj
  have hscaled (i : Fin 4) : aeval t ((x i).map (Int.castRingHom qbar)) =
      (algebraMap qbar s.Fn k * e c) * s.f i := by
    rw [hx i, map_mul, aeval_C, hp_eval, mul_assoc]
  have hroot' (a : qbar) : ∃ i, ((x i).map (Int.castRingHom qbar)).eval a ≠ 0 := by
    obtain ⟨i, hi⟩ := hroot a
    refine ⟨i, ?_⟩
    rw [hx i, eval_mul, eval_C]
    exact mul_ne_zero hk hi
  exact ⟨x, chart_of_polynomials s ht hgen e he x _
    (mul_ne_zero ((_root_.map_ne_zero (algebraMap qbar s.Fn)).mpr hk)
      ((_root_.map_ne_zero e).mpr hc)) hscaled hroot'⟩

end AbcDConjecture.Images
