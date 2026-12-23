/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Examples.Families
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Examples.Identities
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring.RingNF

/-! # Exact images of the cubic and conic parametrizations -/

namespace AbcDConjecture.Examples

open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private theorem cubic_normalized {u v w : K} (hsum : u + v + w = 1)
    (hprod : w ^ 3 = 27 * u * v) :
    ∃ z t : K, z + t = 1 ∧ z ^ 3 = u ∧ t ^ 3 = v ∧ 3 * z * t = w := by
  let p : Polynomial K := Polynomial.X ^ 2 - (Polynomial.X - Polynomial.C (w / 3))
  have hp : p.degree = 2 := by
    dsimp [p]
    rw [Polynomial.degree_sub_eq_left_of_degree_lt, Polynomial.degree_X_pow]
    · norm_num
    · rw [Polynomial.degree_X_sub_C, Polynomial.degree_X_pow]
      norm_num
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (by rw [hp]; norm_num)
  have hroot : z ^ 2 - (z - w / 3) = 0 := by
    simpa [p, Polynomial.eval_sub, Polynomial.eval_X_pow] using hz.eq_zero
  let t := 1 - z
  have hzt : z + t = 1 := by dsimp [t]; ring
  have hmul : z * t = w / 3 := by
    dsimp [t]
    linear_combination -hroot
  have hw : 3 * z * t = w := by
    calc
      3 * z * t = z * t * 3 := by ring
      _ = w := by rw [hmul, div_mul_cancel₀ _ (by norm_num : (3 : K) ≠ 0)]
  have hsum' : z ^ 3 + t ^ 3 = u + v := by
    dsimp [t]
    linear_combination 3 * hroot - hsum
  have hprod' : z ^ 3 * t ^ 3 = u * v := by
    rw [← mul_pow, hmul, div_pow, hprod]
    field_simp
    ring
  have hfactor : (z ^ 3 - u) * (z ^ 3 - v) = 0 := by
    linear_combination z ^ 3 * hsum' - hprod'
  rcases mul_eq_zero.mp hfactor with h | h
  · have hzu := sub_eq_zero.mp h
    have htv : t ^ 3 = v := by linear_combination hsum' - hzu
    exact ⟨z, t, hzt, hzu, htv, hw⟩
  · have hzv := sub_eq_zero.mp h
    have htu : t ^ 3 = u := by linear_combination hsum' - hzv
    exact ⟨t, z, by rw [add_comm, hzt], htu, hzv, by simpa [mul_right_comm] using hw⟩

private theorem cubic_image (x : Fin 4 → K) :
    (∃ a b : K, cubicTuple a b = x) ↔
      (∑ i, x i) = 0 ∧ x 2 ^ 3 = -27 * x 0 * x 1 * x 3 := by
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨(homogeneous_identities a b).1, ?_⟩
    simp [cubicTuple]
    ring
  · rintro ⟨hsum, hprod⟩
    rw [Fin.sum_univ_four] at hsum
    by_cases hx₃ : x 3 = 0
    · have hx₂ : x 2 = 0 :=
        (pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)).mp (by simpa [hx₃] using hprod)
      have hx₁ : x 1 = -x 0 := by linear_combination hsum - hx₂ - hx₃
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (x 0) (by decide : 0 < 3)
      refine ⟨a, -a, ?_⟩
      funext i
      fin_cases i <;> simp [cubicTuple, ha, hx₁, hx₂, hx₃]
      linear_combination -ha
    · let d := -x 3
      have hd : d ≠ 0 := neg_ne_zero.mpr hx₃
      let u := x 0 / d
      let v := x 1 / d
      let w := x 2 / d
      have hsum' : u + v + w = 1 := by
        have hs : x 0 + x 1 + x 2 = d := by dsimp [d]; linear_combination hsum
        dsimp [u, v, w]
        rw [← add_div, ← add_div, hs, div_self hd]
      have hprod' : w ^ 3 = 27 * u * v := by
        have hw : x 2 ^ 3 = 27 * (x 0 * x 1 * d) := by
          dsimp [d]
          linear_combination hprod
        dsimp [u, v, w]
        rw [div_pow, hw]
        field_simp [hd]
      obtain ⟨z, t, hzt, hz, ht, hw⟩ := cubic_normalized hsum' hprod'
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq d (by decide : 0 < 3)
      have h₀ : (c * z) ^ 3 = x 0 := by
        rw [mul_pow, hc, hz]
        exact mul_div_cancel₀ _ hd
      have h₁ : (c * t) ^ 3 = x 1 := by
        rw [mul_pow, hc, ht]
        exact mul_div_cancel₀ _ hd
      have hs : c * z + c * t = c := by rw [← mul_add, hzt, mul_one]
      have h₂ : 3 * (c * z) * (c * t) * (c * z + c * t) = x 2 := by
        rw [hs]
        calc
          3 * (c * z) * (c * t) * c = c ^ 3 * (3 * z * t) := by ring
          _ = x 2 := by
            rw [hc, hw]
            exact mul_div_cancel₀ _ hd
      have h₃ : -(c * z + c * t) ^ 3 = x 3 := by rw [hs, hc]; exact neg_neg _
      refine ⟨c * z, c * t, ?_⟩
      funext i
      fin_cases i <;> assumption

private theorem conic_image (x : Fin 4 → K) :
    (∃ a b : K, conicTuple a b = x) ↔ (∑ i, x i) = 0 ∧ x 1 ^ 2 = 4 * x 0 * x 2 := by
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨(homogeneous_identities a b).2.2, ?_⟩
    simp [conicTuple]
    ring
  · rintro ⟨hsum, hprod⟩
    rw [Fin.sum_univ_four] at hsum
    obtain ⟨a, b, h₀, h₁, h₂⟩ : ∃ a b : K, a ^ 2 = x 0 ∧ 2 * a * b = x 1 ∧ b ^ 2 = x 2 := by
      by_cases hx₀ : x 0 = 0
      · have hx₁ : x 1 = 0 :=
          (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp (by simpa [hx₀] using hprod)
        obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (x 2) (by decide : 0 < 2)
        exact ⟨0, b, by simp [hx₀], by simp [hx₁], hb⟩
      · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (x 0) (by decide : 0 < 2)
        have ha₀ : a ≠ 0 := by
          rintro rfl
          exact hx₀ (by simpa using ha.symm)
        have h2a : 2 * a ≠ 0 := mul_ne_zero (by norm_num) ha₀
        let b := x 1 / (2 * a)
        have hb : 2 * a * b = x 1 := mul_div_cancel₀ _ h2a
        have hb' : (2 * a) ^ 2 * b ^ 2 = (2 * a) ^ 2 * x 2 := by
          rw [← mul_pow, hb, hprod]
          linear_combination -(4 * x 2) * ha
        exact ⟨a, b, ha, hb, mul_left_cancel₀ (pow_ne_zero _ h2a) hb'⟩
    have h₃ : -(a + b) ^ 2 = x 3 := by linear_combination -h₀ - h₁ - h₂ - hsum
    refine ⟨a, b, ?_⟩
    funext i
    fin_cases i <;> assumption

/-- The cubic and conic parametrizations in Remark 6.1 fill their respective loci
in the zero-sum hyperplane. -/
public theorem exact_images (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    (∀ x : Fin 4 → K, (∃ a b : K, cubicTuple a b = x) ↔
      (∑ i, x i) = 0 ∧ x 2 ^ 3 = -27 * x 0 * x 1 * x 3) ∧
    (∀ x : Fin 4 → K, (∃ a b : K, conicTuple a b = x) ↔
      (∑ i, x i) = 0 ∧ x 1 ^ 2 = 4 * x 0 * x 2) :=
  ⟨cubic_image, conic_image⟩

end AbcDConjecture.Examples
