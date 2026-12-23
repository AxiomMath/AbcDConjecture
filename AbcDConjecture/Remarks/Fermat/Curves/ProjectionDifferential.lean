/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Geometry.LogDet.CanonicalDegree
import AbcDConjecture.Geometry.LogDet.Uniformizer
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-! # The pulled-back differential of a diagonal plane curve -/

public section

namespace AbcDConjecture.Plane

open Vojta.Unbounded.Four LogDet

variable {K F : Type*} [Field K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] [IsCurve K F]

attribute [local instance] FunctionField.divisorTheory

omit [IsAlgClosed K] [CharZero K] [IsCurve K F] in
/-- In a diagonal plane chart, every pole of `t` is a pole of `y` of the same order.
At regular places of `t`, `y` is also regular; if `y` vanishes there, `t` is a unit. -/
theorem diagonalChart_orders {n : ℕ} (hn : 0 < n) {A B : K} (hA : A ≠ 0) (hB : B ≠ 0)
    {t y : F} (ht : Nonconstant K t)
    (he : y ^ n = algebraMap K F B * t ^ n + algebraMap K F A) (P : Place K F) :
    (P.ord t < 0 → P.ord y = P.ord t) ∧
    (0 ≤ P.ord t → 0 ≤ P.ord y) ∧ (0 < P.ord y → P.ord t = 0) := by
  have hcast : (0 : ℤ) < n := Int.natCast_pos.mpr hn
  have hBnt : algebraMap K F B * t ^ n ≠ 0 :=
    mul_ne_zero (map_ne_zero (algebraMap K F) |>.mpr hB) (pow_ne_zero _ ht.ne_zero)
  have horder : P.ord (algebraMap K F B * t ^ n) = (n : ℤ) * P.ord t := by
    rw [P.ord_C_mul hB, P.ord_pow]
  have hbase : P.ord (algebraMap K F A) = 0 := P.ord_algebraMap A
  have hpow : P.ord y * (n : ℤ) =
      P.ord (algebraMap K F B * t ^ n + algebraMap K F A) := by
    rw [← he, P.ord_pow, mul_comm]
  have hpole (h : P.ord t < 0) : P.ord y = P.ord t := by
    rw [P.ord_add_of_lt hBnt (by rw [horder, hbase]; exact mul_neg_of_pos_of_neg hcast h),
      horder, mul_comm (n : ℤ)] at hpow
    exact (mul_left_inj' hcast.ne').mp hpow
  refine ⟨hpole, ?_, ?_⟩
  · intro h
    have := P.reg_add (P.reg_mul (P.reg_algebraMap B) (P.reg_pow h n)) (P.reg_algebraMap A)
    exact nonneg_of_mul_nonneg_left (hpow ▸ this) hcast
  · intro hp
    by_contra h
    rcases lt_or_gt_of_ne h with ht' | ht'
    · exact hp.not_gt (hpole ht' ▸ ht')
    · have hb : (0 : ℤ) < P.ord (algebraMap K F B * t ^ n) := by
        rw [horder]; exact mul_pos hcast ht'
      rw [add_comm, P.ord_add_of_lt (map_ne_zero (algebraMap K F) |>.mpr hA)
        (hbase ▸ hb), hbase] at hpow
      exact (mul_pos hp hcast).ne' hpow

/-- The differential `dt / y^(n-1)` pulls back from the degree-`n` diagonal plane
curve. Its order is at least `(n-3)` times the pole order of `t`: at a pole the
extra contribution is the ramification index minus one. The global differential
bound gives the Riemann–Hurwitz inequality needed for the projection. -/
theorem diagonalChart_genus {n : ℕ} (hn : 3 ≤ n) {A B : K} (hA : A ≠ 0) (hB : B ≠ 0)
    {t y : F} (ht : Nonconstant K t)
    (he : y ^ n = algebraMap K F B * t ^ n + algebraMap K F A) :
    ((n : ℤ) - 3) * (fdeg (k := K) t : ℤ) ≤ 2 * (genus K F : ℤ) - 2 := by
  have hn₀ : 0 < n := by omega
  have hy : y ≠ 0 := by
    obtain ⟨P, hp⟩ := ht.exists_pole
    have h := (diagonalChart_orders hn₀ hA hB ht he P).1 hp
    intro e
    rw [e, P.ord_zero] at h
    omega
  have htn := pow_ne_zero (n - 1) ht.ne_zero
  have hyn := pow_ne_zero (n - 1) hy
  let : CharZero F := Algebra.charZero_of_charZero K F
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  have hnZ : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  obtain ⟨s, C, hs, hC, hord⟩ := exists_canonical_divisor K F
  have hs' : Nonconstant K s := nonconstant_iff_transcendental.mpr hs
  obtain ⟨D, hDs, _⟩ := exists_parameter_derivation hs'
  obtain ⟨Dt, hDt, _⟩ := exists_parameter_derivation ht
  have hDt₀ : D t ≠ 0 := by
    intro h
    have hD := derivation_eq_smul_of_normalized ht hDt D
    rw [h, zero_smul] at hD
    simp [hD] at hDs
  let E := C + divs (k := K) (D t / y ^ (n - 1))
  have hE : deg E = deg C := by simp [E, deg_divs]
  have hlocal (P : Place K F) : ((n : ℤ) - 3) * poles (k := K) t P ≤ E P := by
    obtain ⟨u, hu⟩ := P.exists_ord_one
    obtain ⟨δ, hδu, _, hreg, horder⟩ := exists_uniformizer_derivation P u hu
    obtain ⟨hδs, hδord⟩ := hord P u hu δ hδu
    have hδ := derivation_eq_smul_of_normalized hs' hDs δ
    have hδt : δ t = δ s * D t := by
      conv_lhs => rw [hδ]
      simp only [Derivation.smul_apply, smul_eq_mul]
    have hδt₀ : δ t ≠ 0 := by rw [hδt]; exact mul_ne_zero hδs hDt₀
    have hEP : E P = P.ord (δ t) - ((n : ℤ) - 1) * P.ord y := by
      rw [show E P = C P + divs (k := K) (D t / y ^ (n - 1)) P from Finsupp.add_apply _ _ _,
        divs_apply, P.ord_div hDt₀ hyn, P.ord_pow, hnZ, hδt, P.ord_mul hδs hDt₀, hδord]
      ring
    obtain ⟨hpole, hfinite, hunit⟩ := diagonalChart_orders hn₀ hA hB ht he P
    by_cases hp : P.ord t < 0
    · rw [hEP, (horder t hp.ne).2, hpole hp, poles_apply_of_neg hp]
      have hle : P.ord t ≤ -1 := by omega
      linarith only [hle]
    have htreg : P.Reg t := le_of_not_gt hp
    rw [poles_apply_eq_zero.mpr htreg, mul_zero, hEP]
    rcases (hfinite htreg).eq_or_lt with hyord | hyord
    · rw [← hyord, mul_zero, sub_zero]
      exact hreg t htreg
    -- Here the other affine parameter `y` is used for the differential.
    have hd := congrArg δ he
    simp only [map_add, δ.leibniz, δ.leibniz_pow, δ.map_algebraMap, smul_eq_mul,
      nsmul_eq_mul, mul_zero, add_zero] at hd
    have hd' : y ^ (n - 1) * δ y = algebraMap K F B * (t ^ (n - 1) * δ t) := by
      refine mul_left_cancel₀ hnF ?_
      rw [hd, mul_left_comm]
    have hδy := (horder y hyord.ne').1
    have hv := congrArg P.ord hd'
    rw [P.ord_mul hyn hδy, P.ord_pow, hnZ, P.ord_C_mul hB,
      P.ord_mul htn hδt₀, P.ord_pow, hunit hyord, mul_zero, zero_add] at hv
    rw [← hv]
    simpa only [add_sub_cancel_left] using hreg y (hfinite htreg)
  have hle : ((n : ℤ) - 3) • poles (k := K) t ≤ E := by
    intro P
    simpa only [Finsupp.smul_apply, Int.zsmul_eq_mul] using hlocal P
  have hdeg := deg_mono hle
  rw [map_zsmul, Int.zsmul_eq_mul, deg_poles, hE] at hdeg
  exact hdeg.trans hC

end AbcDConjecture.Plane
