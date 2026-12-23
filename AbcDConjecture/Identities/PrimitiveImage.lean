/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Identities.Definitions
public import AbcDConjecture.Remarks.Reparametrization
public import AbcDConjecture.Transcendence.Basic
public import Mathlib.RingTheory.Nullstellensatz
import AbcDConjecture.Geometry.Plane.Descent.BinaryForms
import AbcDConjecture.Geometry.Plane.Descent.Pullback
import AbcDConjecture.Identities.RootCount
import AbcDConjecture.Remarks.Reparametrization.Image
import AbcDConjecture.Identities.IdentityExtension
import AbcDConjecture.Identities.IndexExtension
import AbcDConjecture.Identities.PullbackValues
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Polynomial.Tower

/-! # Rational projective values of a primitive representative (Remark 5.1) -/

public section

namespace AbcDConjecture.Identities

open AbcDConjecture.Transcendence (qbar)
open Polynomial AbcDConjecture.Plane.Descent

/-- A nonconstant pullback preserves the image ideal after extension to `qbar`, as used for the
same-curve assertion in Remark 5.1. -/
private theorem IsPullback.geometricImage {ι : Type*} [Fintype ι]
    {f G : ι → Polynomial ℚ} {w : RatFunc ℚ} (h : IsPullback f G w)
    (hw : 0 < binaryDegree ℚ w) (j : ι) :
    MvPolynomial.vanishingIdeal qbar
        {PolynomialImage.ratio (fun i ↦ (f i).map (algebraMap ℚ qbar)) j} =
      MvPolynomial.vanishingIdeal qbar
        {PolynomialImage.ratio (fun i ↦ (G i).map (algebraMap ℚ qbar)) j} := by
  let m := algebraMap ℚ qbar
  let p := w.num.map m
  let q := w.denom.map m
  let P := algebraMap (Polynomial qbar) (RatFunc qbar)
  let φ := P p / P q
  have hq : P q ≠ 0 := RatFunc.algebraMap_ne_zero (Polynomial.map_ne_zero w.denom_ne_zero)
  -- Extending the reduced pair preserves both degrees, so the new function is nonconstant.
  have hext : φ = ratFuncCoeffMap (L := qbar) w := by
    simpa only [ratFuncCoeffMap_num, ratFuncCoeffMap_denom] using
      (RatFunc.num_div_denom (ratFuncCoeffMap (L := qbar) w))
  have hφ : ¬ ∃ a, φ = RatFunc.C a := by
    rw [hext, RatFunc.eq_C_iff]
    simp only [ratFuncCoeffMap_num, ratFuncCoeffMap_denom,
      natDegree_map_eq_of_injective (algebraMap ℚ qbar).injective]
    rintro ⟨hn, hd⟩
    simp [binaryDegree, hn, hd] at hw
  obtain ⟨c, hc, hsub⟩ := h
  let F : Polynomial ℚ →ₐ[ℚ] RatFunc qbar := aeval (RatFunc.X : RatFunc qbar)
  have hF (u : Polynomial ℚ) : F u = P (u.map m) := by
    change aeval (RatFunc.X : RatFunc qbar) u = _
    rw [← aeval_map_algebraMap (A := qbar), RatFunc.aeval_X_left_eq_algebraMap]
  let g i := (G i).map m
  let s := F (C c) * P q ^ maxCoordinateDegree G
  have hs : s ≠ 0 := mul_ne_zero
    (by simpa only [F, aeval_C] using (_root_.map_ne_zero (algebraMap ℚ (RatFunc qbar))).mpr hc)
    (pow_ne_zero _ hq)
  have hscale (i : ι) : P ((f i).map m) = s * aeval φ (g i) := by
    rw [← hF, hsub i, map_mul, map_binaryEval, hF w.num, hF w.denom,
      binaryEval_finite (degree_le_max G i) _ hq, ← mul_assoc]
    rw [show g i = (G i).map m from rfl, aeval_map_algebraMap]
  have hratio : PolynomialImage.ratio (fun i ↦ (f i).map m) j =
      fun i ↦ aeval φ (g i) / aeval φ (g j) := by
    funext i
    change P ((f i).map m) / P ((f j).map m) = _
    rw [hscale i, hscale j, mul_div_mul_left _ _ hs]
  rw [hratio]
  exact vanishingIdeal_ratios_aeval_eq g (g j) φ hφ

/-- Descent to a primitive identity as in Remark 5.1 preserves the geometric image ideal. Every
rational projective value of the original parametrization, including its value at infinity, occurs
in the primitive one. -/
theorem exists_primitive_image {ι : Type*} [Fintype ι] {f : ι → Polynomial ℚ}
    (hf : IsIdentity f) (hi : IsImprimitive f) (j : ι) :
    ∃ G : ι → Polynomial ℚ, IsIdentity G ∧ IsPrimitive G ∧
      maxCoordinateDegree G < maxCoordinateDegree f ∧
      MvPolynomial.vanishingIdeal qbar
        {PolynomialImage.ratio (fun i ↦ (f i).map (algebraMap ℚ qbar)) j} =
      MvPolynomial.vanishingIdeal qbar
        {PolynomialImage.ratio (fun i ↦ (G i).map (algebraMap ℚ qbar)) j} ∧
      ∀ r : Option ℚ, ∃ (s : Option ℚ) (c : ℚ), c ≠ 0 ∧
        ∀ i, parameterValue f r i = c * parameterValue G s i := by
  let : Nonempty ι := ⟨j⟩
  induction hd : maxCoordinateDegree f using Nat.strong_induction_on generalizing f with
  | h d ih =>
    obtain ⟨G, w, hG, hw, hsub⟩ := hi
    have hwpos : 0 < binaryDegree ℚ w := Nat.zero_lt_of_lt hw
    obtain ⟨hdeg, hvalues, -⟩ := hsub.values hG hwpos
    have hGpos := (hG.extension (L := qbar)).2.2
    have hlt : maxCoordinateDegree G < d := by
      rw [← hd, hdeg]
      simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hw hGpos
    have himage := hsub.geometricImage hwpos j
    have hval (r : Option ℚ) : ∃ (s : Option ℚ) (c : ℚ), c ≠ 0 ∧
        ∀ i, parameterValue f r i = c * parameterValue G s i := by
      obtain ⟨c, hc, he⟩ := hvalues r
      exact ⟨_, c, hc, he⟩
    by_cases hp : IsImprimitive G
    · obtain ⟨H, hH, hprim, hlt', himage', hval'⟩ := ih _ hlt hG hp rfl
      refine ⟨H, hH, hprim, hlt'.trans hlt, himage.trans himage', fun r ↦ ?_⟩
      obtain ⟨s, a, ha, he⟩ := hval r
      obtain ⟨t, b, hb, he'⟩ := hval' s
      exact ⟨t, a * b, mul_ne_zero ha hb, fun i ↦ by rw [he i, he' i, mul_assoc]⟩
    · exact ⟨G, hG, hp, hlt, himage, hval⟩

end AbcDConjecture.Identities
