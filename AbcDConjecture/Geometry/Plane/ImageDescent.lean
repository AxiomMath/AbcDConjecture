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
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Nullstellensatz
import AbcDConjecture.Geometry.Plane.Descent.PolynomialTuple
import AbcDConjecture.Geometry.Plane.Descent.Pullback
import AbcDConjecture.Geometry.Plane.ImageField
import AbcDConjecture.Geometry.Plane.Parameter
import AbcDConjecture.Geometry.Plane.PolynomialHeight
import AbcDConjecture.Geometry.Plane.Ramification
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CoordinateRing
import AbcDConjecture.Vojta.Unbounded.Four.Plane.Degree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Degree and marked-point inequalities under a polynomial parametrization -/

public section

open AbcDConjecture.Vojta.Unbounded.Four
open AbcDConjecture.Transcendence (qbar)

namespace AbcDConjecture.Plane

open Polynomial Descent
open scoped IntermediateField

private theorem curve_eq_of_ideal_eq {s S : Curve} (h : s.ideal = S.ideal) : s = S := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h
  have hd := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).2
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
  have hm := congrArg MonomialOrder.lex.leadingCoeff hu
  rw [MonomialOrder.leadingCoeff_mul, s.valid.monic, S.valid.monic, one_mul, hc,
    MonomialOrder.leadingCoeff_C] at hm
  apply Curve.ext
  calc
    s.poly = s.poly * 1 := (mul_one _).symm
    _ = s.poly * ↑u := by rw [hc, hm, map_one]
    _ = S.poly := hu

private theorem image_coords {x : Fin 4 → Polynomial qbar} (h : IsNonconstantPolynomialRelation x)
    {s : Curve} (e : s.Fn →ₐ[qbar] RatFunc qbar)
    (he : ∀ i : Fin 2, e (s.χ i) =
      algebraMap (Polynomial qbar) (RatFunc qbar) (x i.succ.castSucc) /
        algebraMap (Polynomial qbar) (RatFunc qbar) (x 0)) (i : Fin 4) :
    let f := algebraMap (Polynomial qbar) (RatFunc qbar)
    e (s.f i) * f (x 0) = f (x i) := by
  intro f
  have h0 : f (x 0) ≠ 0 := RatFunc.algebraMap_ne_zero (h.1 0)
  have hy := he 0
  have hz := he 1
  change e (s.χ 0) = f (x 1) / f (x 0) at hy
  change e (s.χ 1) = f (x 2) / f (x 0) at hz
  have hy' := (eq_div_iff h0).mp hy
  have hz' := (eq_div_iff h0).mp hz
  fin_cases i
  · simp [Curve.f, coords]
  · exact hy'
  · exact hz'
  · have hx := congrArg f h.2.1
    rw [map_sum, Fin.sum_univ_four, map_zero] at hx
    change e (-1 - s.χ 0 - s.χ 1) * f (x 0) = f (x 3)
    rw [map_sub, map_sub, map_neg, map_one, sub_mul, sub_mul, neg_mul, one_mul, hy', hz']
    linear_combination -hx

private theorem image_nonconstant {x : Fin 4 → Polynomial qbar}
    (h : IsNonconstantPolynomialRelation x) {s : Curve} (e : s.Fn →ₐ[qbar] RatFunc qbar)
    (he : ∀ i, e (s.f i) * algebraMap (Polynomial qbar) (RatFunc qbar) (x 0) =
      algebraMap (Polynomial qbar) (RatFunc qbar) (x i)) : e.fieldRange ≠ ⊥ := by
  intro hbot
  apply h.2.2.2
  refine ⟨x 0, fun i ↦ ?_⟩
  have hm : e (s.f i) ∈ e.fieldRange := AlgHom.mem_fieldRange.mpr ⟨s.f i, rfl⟩
  rw [hbot, IntermediateField.mem_bot] at hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, RatFunc.algebraMap_injective qbar ?_⟩
  rw [map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, hc, he]

private noncomputable def rangeEquiv {s : Curve} (e : s.Fn →ₐ[qbar] RatFunc qbar) :
    s.Fn ≃ₐ[qbar] e.fieldRange := by
  let f := e.codRestrict e.fieldRange.toSubalgebra fun x ↦ AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩
  exact AlgEquiv.ofBijective f ⟨f.injective, fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.mp hy
    exact ⟨x, Subtype.ext hx⟩⟩

/-- The parameter height is the cover degree times the plane degree, while the logarithmic
marked degree of the parameter line dominates the pullback of the logarithmic marked degree. -/
theorem image_descent (x : Fin 4 → Polynomial qbar)
    (h : IsNonconstantPolynomialRelation x) (s : Curve)
    (hs : let f := algebraMap (Polynomial qbar) (RatFunc qbar)
          MvPolynomial.vanishingIdeal qbar {fun i : Fin 2 ↦ f (x i.succ.castSucc) / f (x 0)} =
            s.ideal) :
    s.g = 0 ∧ ∃ d : ℕ, 0 < d ∧ maxCoordinateDegree x = d * s.m ∧
      (d : ℤ) * ((s.r : ℤ) - 2) ≤ (geometricRootCount x : ℤ) - 2 := by
  classical
  let f := algebraMap (Polynomial qbar) (RatFunc qbar)
  obtain ⟨S, hS, e, he, -⟩ := image_field x h
  have hSs : S = s := curve_eq_of_ideal_eq (hS.symm.trans hs)
  subst S
  have hx (i : Fin 4) := image_coords h e he i
  have hE := image_nonconstant h e hx
  -- Transport the Lüroth parameter from the realized subfield back to the image field.
  let r : RatFunc qbar ≃ₐ[qbar] s.Fn := (RatFunc.Luroth.algEquiv hE).trans (rangeEquiv e).symm
  let t := r RatFunc.X
  have ht : Nonconstant qbar t := parameter_X_nonconstant.map r.toAlgHom
  have htgen : qbar⟮t⟯ = ⊤ := by
    have hr := IntermediateField.adjoin_map (F := qbar)
      (S := ({RatFunc.X} : Set (RatFunc qbar))) r.toAlgHom
    rw [RatFunc.adjoin_X, ← AlgHom.fieldRange_eq_map, AlgEquiv.fieldRange_eq_top,
      Set.image_singleton] at hr
    exact hr.symm
  let w := RatFunc.Luroth.generator e.fieldRange
  have hgenw : e t = w := by
    change e ((rangeEquiv e).symm (RatFunc.Luroth.algEquiv hE RatFunc.X)) =
      RatFunc.Luroth.generator e.fieldRange
    rw [← RatFunc.Luroth.algEquiv_X hE]
    exact congrArg Subtype.val ((rangeEquiv e).apply_symm_apply _)
  have hw : Nonconstant qbar w := hgenw ▸ ht.map e
  let : DivisorTheory.{0, 0} qbar := FunctionField.divisorTheory
  let : IsCurve qbar (RatFunc qbar) := ⟨RatFunc.X, parameter_X_nonconstant, by
    apply Module.finite_of_finrank_pos
    rw [RatFunc.finrank_eq_max_natDegree]
    simp⟩
  have hd : fdeg (k := qbar) w = binaryDegree qbar w := by
    rw [hw.fdeg_eq, RatFunc.finrank_eq_max_natDegree, binaryDegree]
  have hsn := s.f_ne_zero
  obtain ⟨p, c, hc, hp, hpr, hpc⟩ := rational_tuple_polynomials
    (fun i ↦ r.symm (s.f i)) (fun i ↦ (_root_.map_ne_zero r.symm).mpr (hsn i))
  have hpt (i : Fin 4) : aeval t (p i) = r c * s.f i := by
    have hh := congrArg r (hpc i)
    rw [map_mul, r.apply_symm_apply, ← RatFunc.aeval_X_left_eq_algebraMap] at hh
    exact (aeval_algHom_apply r.toAlgHom RatFunc.X (p i)).trans hh
  have hscale := degree_marks_scale (K := qbar) s.f hsn ((_root_.map_ne_zero r).mpr hc)
  have hpt' : (fun i ↦ aeval t (p i)) = fun i ↦ r c * s.f i := funext hpt
  have hheight := (polynomial_height t ht htgen p hp hpr).1
  change deg (lineDiv qbar (fun i ↦ aeval t (p i))) = _ at hheight
  rw [hpt', hscale.1, s.deg_lineDiv, Nat.cast_inj] at hheight
  have hmarks := projectiveRootSet_ncard t ht htgen p hp hpr
  rw [hpt', hscale.2] at hmarks
  -- The substituted tuple represents the original source map up to a common scalar.
  obtain ⟨q, hqn, hqr, hqdeg, hqw, hqm⟩ := rational_tuple_pullback w hw p hp hpr
  let b := f w.denom ^ maxCoordinateDegree p * e (r c) / f (x 0)
  have hb : b ≠ 0 := div_ne_zero (mul_ne_zero
    (pow_ne_zero _ (RatFunc.algebraMap_ne_zero w.denom_ne_zero))
    ((_root_.map_ne_zero (e.comp r.toAlgHom)).mpr hc)) (RatFunc.algebraMap_ne_zero (h.1 0))
  have hqx : (fun i ↦ f (q i)) = fun i ↦ b * f (x i) := by
    funext i
    have hwt : aeval w (p i) = e (r c) * e (s.f i) := by
      have hh := congrArg e (hpt i)
      rw [map_mul] at hh
      rw [← hgenw]
      exact (aeval_algHom_apply e t (p i)).trans hh
    rw [hqw, hwt, ← hx i]
    change _ = (f w.denom ^ maxCoordinateDegree p * e (r c) / f (x 0)) *
      (e (s.f i) * f (x 0))
    have h0 : f (x 0) ≠ 0 := RatFunc.algebraMap_ne_zero (h.1 0)
    rw [mul_comm (e (s.f i)) (f (x 0)),
      ← mul_assoc (_ / f (x 0)) (f (x 0)) (e (s.f i)), div_mul_cancel₀ _ h0, mul_assoc]
  have hscale' := degree_marks_scale (K := qbar) (fun i ↦ f (x i))
    (fun i ↦ RatFunc.algebraMap_ne_zero (h.1 i)) hb
  have hpx := polynomial_height RatFunc.X parameter_X_nonconstant RatFunc.adjoin_X x h.1 h.2.2.1
  have hpq := polynomial_height RatFunc.X parameter_X_nonconstant RatFunc.adjoin_X q hqn hqr
  simp only [RatFunc.aeval_X_left_eq_algebraMap] at hpx hpq
  have hD : maxCoordinateDegree q = maxCoordinateDegree x := by
    have hq' := hpq.1
    rwa [hqx, hscale'.1, hpx.1, Nat.cast_inj, eq_comm] at hq'
  have hN : ({P : Place qbar (RatFunc qbar) | P.value w ∈ projectiveRootSet p}).ncard =
      geometricRootCount x := by
    rw [← hqm, hqx, hscale'.2, hpx.2]
  have hin := marked_fiber_bound RatFunc.X w parameter_X_nonconstant RatFunc.adjoin_X hw
    (projectiveRootSet p) (projectiveRootSet_finite p hp)
  rw [hmarks, hN] at hin
  refine ⟨(rational_parameter t ht htgen).1, fdeg (k := qbar) w, hw.fdeg_pos, ?_, hin⟩
  rw [← hD, hqdeg, ← hd, ← hheight]

end AbcDConjecture.Plane
