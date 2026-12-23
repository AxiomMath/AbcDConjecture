/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Identities.RootCount
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Localization.FractionRing
import AbcDConjecture.Geometry.Plane.Descent.BinaryForms
import AbcDConjecture.Geometry.Plane.Descent.PolynomialTuple
import AbcDConjecture.Geometry.Plane.Descent.Pullback
import AbcDConjecture.Geometry.Plane.PolynomialHeight
import AbcDConjecture.Geometry.Plane.Ramification
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Degree and marked points under reparametrization -/

public section

noncomputable section

open AbcDConjecture.Plane AbcDConjecture.Plane.Descent AbcDConjecture.Vojta.Unbounded.Four
open Polynomial
open scoped IntermediateField

namespace AbcDConjecture

namespace PolynomialImage

variable {K ι : Type*} [Field K]

/-- The coordinate ratios of a polynomial parametrization in the chart indexed by `j`. -/
@[expose]
def ratio (x : ι → Polynomial K) (j i : ι) : RatFunc K :=
  algebraMap (Polynomial K) (RatFunc K) (x i) / algebraMap (Polynomial K) (RatFunc K) (x j)

/-- The function field of the parametrized image, inside the function field of the source. -/
abbrev field (x : ι → Polynomial K) (j : ι) : IntermediateField K (RatFunc K) :=
  IntermediateField.adjoin K (Set.range (ratio x j))

/-- The chart coordinates on the image, regarded as elements of its own function field. -/
@[expose]
def coords (x : ι → Polynomial K) (j i : ι) : field x j :=
  ⟨ratio x j i, IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩

/-- The degree of the hyperplane divisor on the normalization of the parametrized image. -/
@[expose]
def degree [Finite ι] [Nonempty ι] (x : ι → Polynomial K) (j : ι) : ℕ :=
  (deg (lineDiv K (coords x j))).toNat

/-- The number of points of the normalization lying above the coordinate hyperplanes. -/
@[expose]
def markCount (x : ι → Polynomial K) (j : ι) : ℕ :=
  (marks K (coords x j)).ncard

end PolynomialImage

universe u

private theorem isCurve_of_parameter {K F : Type*} [Field K] [Field F] [Algebra K F]
    {t : F} (ht : Nonconstant K t) (htgen : K⟮t⟯ = ⊤) : IsCurve K F := by
  refine ⟨t, ht, Module.finite_of_finrank_pos ?_⟩
  rw [htgen, IntermediateField.finrank_top]
  exact Nat.one_pos

/-- A nonconstant polynomial parametrization of degree `e` multiplies the hyperplane degree by
`e`. The degree of the logarithmic divisor on the source is at least `e` times the corresponding
degree on the image normalization. The resulting descent of the inequality at every positive
slope also holds when either logarithmic degree is zero. -/
theorem reparametrization_ratio {K : Type u} {ι : Type*}
    [Field K] [IsAlgClosed K] [CharZero K] [Fintype ι]
    (x : ι → Polynomial K) (j : ι) (hx : ∀ i, x i ≠ 0)
    (hroot : ∀ a : K, ∃ i, (x i).eval a ≠ 0) (himage : PolynomialImage.field x j ≠ ⊥) :
    letI : Nonempty ι := ⟨j⟩
    let e := Module.finrank (PolynomialImage.field x j) (RatFunc K)
    let m := PolynomialImage.degree x j
    let r := PolynomialImage.markCount x j
    let D := maxCoordinateDegree x
    let N := geometricRootCount x
    0 < e ∧ D = e * m ∧ (e : ℤ) * ((r : ℤ) - 2) ≤ (N : ℤ) - 2 ∧
      ∀ c : ℝ, 0 < c → c * ((N : ℝ) - 2) ≤ D → c * ((r : ℝ) - 2) ≤ m := by
  classical
  let : Nonempty ι := ⟨j⟩
  let E := PolynomialImage.field x j
  let f := algebraMap (Polynomial K) (RatFunc K)
  let y := PolynomialImage.coords x j
  -- The Lüroth parameter on the normalization pulls back to `w` on the source line.
  let a := RatFunc.Luroth.algEquiv himage
  let t := a RatFunc.X
  let w := RatFunc.Luroth.generator E
  have hgen : E = K⟮w⟯ := RatFunc.Luroth.eq_adjoin_generator
  have ht : Nonconstant K t := parameter_X_nonconstant.map a.toAlgHom
  have hw : Nonconstant K w := RatFunc.Luroth.generator_spec himage
  have htw : E.val t = w := RatFunc.Luroth.algEquiv_X himage
  have htgen : K⟮t⟯ = ⊤ := by
    have ha := IntermediateField.adjoin_map (F := K)
      (S := ({RatFunc.X} : Set (RatFunc K))) a.toAlgHom
    rw [RatFunc.adjoin_X, ← AlgHom.fieldRange_eq_map, AlgEquiv.fieldRange_eq_top,
      Set.image_singleton] at ha
    exact ha.symm
  let : DivisorTheory.{u, u} K := FunctionField.divisorTheory
  let : IsCurve K (RatFunc K) := isCurve_of_parameter parameter_X_nonconstant RatFunc.adjoin_X
  let : IsCurve K E := isCurve_of_parameter ht htgen
  have he : Module.finrank E (RatFunc K) = fdeg (k := K) w := by
    rw [hw.fdeg_eq, ← hgen]
  have hd : fdeg (k := K) w = binaryDegree K w := by
    rw [hw.fdeg_eq, RatFunc.finrank_eq_max_natDegree, binaryDegree]
  have hfj := RatFunc.algebraMap_ne_zero (hx j)
  have hy (i : ι) : E.val (y i) = f (x i) / f (x j) := rfl
  have hyn (i : ι) : y i ≠ 0 := by
    apply (_root_.map_ne_zero E.val).mp
    rw [hy]
    exact div_ne_zero (RatFunc.algebraMap_ne_zero (hx i)) hfj
  -- Choose a polynomial representative of the normalized image coordinates.
  obtain ⟨p, b, hb, hp, hpr, hpb⟩ := rational_tuple_polynomials
    (fun i ↦ a.symm (y i)) (fun i ↦ (_root_.map_ne_zero a.symm).mpr (hyn i))
  have hpt : (fun i ↦ aeval t (p i)) = fun i ↦ a b * y i := by
    funext i
    have hh := congrArg a (hpb i)
    rw [map_mul, a.apply_symm_apply, ← RatFunc.aeval_X_left_eq_algebraMap] at hh
    exact (aeval_algHom_apply a.toAlgHom RatFunc.X (p i)).trans hh
  have htarget := degree_marks_scale (K := K) y hyn ((_root_.map_ne_zero a).mpr hb)
  have hm := (polynomial_height t ht htgen p hp hpr).1
  change deg (lineDiv K (fun i ↦ aeval t (p i))) = _ at hm
  rw [hpt, htarget.1] at hm
  have hm' : PolynomialImage.degree x j = maxCoordinateDegree p := by
    change (deg (lineDiv K y)).toNat = _
    rw [hm, Int.toNat_natCast]
  have hr := projectiveRootSet_ncard t ht htgen p hp hpr
  rw [hpt, htarget.2] at hr
  -- Substitution into that representative recovers the source tuple up to a common scalar.
  obtain ⟨q, hqn, hqr, hqdeg, hqw, hqm⟩ := rational_tuple_pullback w hw p hp hpr
  let s := f w.denom ^ maxCoordinateDegree p * E.val (a b) / f (x j)
  have hs : s ≠ 0 := div_ne_zero (mul_ne_zero
    (pow_ne_zero _ (RatFunc.algebraMap_ne_zero w.denom_ne_zero))
    ((_root_.map_ne_zero (E.val.comp a.toAlgHom)).mpr hb)) hfj
  have hqx : (fun i ↦ f (q i)) = fun i ↦ s * f (x i) := by
    funext i
    have hw' : aeval w (p i) = E.val (a b) * E.val (y i) := by
      rw [← htw]
      exact (aeval_algHom_apply E.val t (p i)).trans (by rw [congrFun hpt i, map_mul])
    rw [hqw, hw', hy]
    dsimp only [s]
    simp only [div_eq_mul_inv]
    ac_rfl
  have hsource := degree_marks_scale (K := K) (fun i ↦ f (x i))
    (fun i ↦ RatFunc.algebraMap_ne_zero (hx i)) hs
  have hpx := polynomial_height RatFunc.X parameter_X_nonconstant RatFunc.adjoin_X x hx hroot
  have hpq := polynomial_height RatFunc.X parameter_X_nonconstant RatFunc.adjoin_X q hqn hqr
  simp only [RatFunc.aeval_X_left_eq_algebraMap] at hpx hpq
  have hD : maxCoordinateDegree q = maxCoordinateDegree x := by
    have hq' := hpq.1
    rwa [hqx, hsource.1, hpx.1, Nat.cast_inj, eq_comm] at hq'
  have hN : ({P : Place K (RatFunc K) | P.value w ∈ projectiveRootSet p}).ncard =
      geometricRootCount x := by
    rw [← hqm, hqx, hsource.2, hpx.2]
  have hRH := marked_fiber_bound RatFunc.X w parameter_X_nonconstant RatFunc.adjoin_X hw
    (projectiveRootSet p) (projectiveRootSet_finite p hp)
  rw [hr, hN, ← he] at hRH
  have hepos : 0 < Module.finrank E (RatFunc K) := he ▸ hw.fdeg_pos
  have hheight : maxCoordinateDegree x = Module.finrank E (RatFunc K) *
      PolynomialImage.degree x j := by
    rw [← hD, hqdeg, he, hd, hm']
  refine ⟨hepos, hheight, hRH, ?_⟩
  intro c hc hDc
  have hepos' : 0 < (Module.finrank E (RatFunc K) : ℝ) := by exact_mod_cast hepos
  have hRH' : (Module.finrank E (RatFunc K) : ℝ) * ((PolynomialImage.markCount x j : ℝ) - 2)
      ≤ (geometricRootCount x : ℝ) - 2 := by exact_mod_cast hRH
  refine le_of_mul_le_mul_left ?_ hepos'
  calc
    _ = c * ((Module.finrank E (RatFunc K) : ℝ) * ((PolynomialImage.markCount x j : ℝ) - 2)) :=
      mul_left_comm _ _ _
    _ ≤ c * ((geometricRootCount x : ℝ) - 2) := mul_le_mul_of_nonneg_left hRH' hc.le
    _ ≤ (maxCoordinateDegree x : ℝ) := hDc
    _ = _ := by exact_mod_cast hheight

end AbcDConjecture
