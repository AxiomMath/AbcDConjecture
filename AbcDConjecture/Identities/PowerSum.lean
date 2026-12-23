/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Tactic.Ring.RingNF

/-!
# The Browkin–Brzeziński power-sum identity

The recurrence for the two-variable power sums gives positive coefficients in the
basis of products of powers of `x + y` and `-(x * y)`.
-/

open scoped BigOperators

namespace AbcDConjecture

universe u

private def powerSumCoeff : ℕ → ℕ → ℕ
  | 0, i => if i = 0 then 2 else 0
  | 1, i => if i = 0 then 1 else 0
  | k + 2, i => powerSumCoeff (k + 1) i + (if i = 0 then 0 else powerSumCoeff k (i - 1))

private theorem powerSumCoeff_pos (k i : ℕ) : 0 < powerSumCoeff k i ↔ 2 * i ≤ k := by
  induction k using Nat.twoStepInduction generalizing i with
  | zero => cases i <;> simp [powerSumCoeff]
  | one =>
    cases i <;> simp [powerSumCoeff]
    omega
  | more k ih₀ ih₁ =>
    cases i with
    | zero => simpa [powerSumCoeff] using ih₁ 0
    | succ i =>
      simp only [powerSumCoeff, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
      have h₀ := ih₀ i
      have h₁ := ih₁ (i + 1)
      omega

private theorem sum_powerSumCoeff {R : Type*} [CommRing R] (x y : R) (k m : ℕ)
    (hm : k / 2 < m) :
    ∑ i ∈ Finset.range m, (powerSumCoeff k i : R) * (-(x * y)) ^ i * (x + y) ^ (k - 2 * i) =
      x ^ k + y ^ k := by
  induction k using Nat.twoStepInduction generalizing m with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ t, m = 1 + t := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_add, Finset.sum_range_one]
    simp [powerSumCoeff, Nat.one_add]
    ring
  | one =>
    obtain ⟨m, rfl⟩ : ∃ t, m = 1 + t := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_add, Finset.sum_range_one]
    simp [powerSumCoeff, Nat.one_add]
  | more k ih₀ ih₁ =>
    obtain ⟨m, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    have h₁ :
        (∑ i ∈ Finset.range (m + 1), (powerSumCoeff (k + 1) i : R) * (-(x * y)) ^ i *
          (x + y) ^ (k + 2 - 2 * i)) = (x + y) * (x ^ (k + 1) + y ^ (k + 1)) := by
      rw [← ih₁ (m + 1) (by omega), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : 2 * i ≤ k + 1
      · rw [show k + 2 - 2 * i = k + 1 - 2 * i + 1 by omega, pow_succ]
        ac_rfl
      · have hz : powerSumCoeff (k + 1) i = 0 := by
          have hp := powerSumCoeff_pos (k + 1) i
          omega
        simp [hz]
    have h₀ :
        (∑ i ∈ Finset.range (m + 1), ((if i = 0 then 0 else powerSumCoeff k (i - 1) : ℕ) : R) *
          (-(x * y)) ^ i * (x + y) ^ (k + 2 - 2 * i)) =
          (-(x * y)) * (x ^ k + y ^ k) := by
      rw [← ih₀ m (by omega), Finset.mul_sum, Nat.add_comm m 1, Finset.sum_range_add,
        Finset.sum_range_one]
      simp only [ite_true, Nat.cast_zero, zero_mul, zero_add]
      apply Finset.sum_congr rfl
      intro i _
      rw [show 1 + i = i + 1 by omega,
        show k + 2 - 2 * (i + 1) = k - 2 * i by omega, pow_succ]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      ac_rfl
    simp only [powerSumCoeff, Nat.cast_add, add_mul, Finset.sum_add_distrib, h₁, h₀]
    simp only [pow_succ]
    ring

/-- The Browkin–Brzeziński identity for exponent `2 * n - 3`, with nonzero integer
coefficients independent of the choice of commutative ring and its elements `x` and `y`. -/
public theorem exists_browkin_brzezinski_coeffs (n : ℕ) (hn : 2 ≤ n) :
    ∃ γ : ℕ → ℤ, (∀ i ≤ n - 2, γ i ≠ 0) ∧
      ∀ {R : Type u} [CommRing R] (x y : R),
        x ^ (2 * n - 3) + y ^ (2 * n - 3) =
          ∑ i ∈ Finset.range (n - 1), (γ i : R) * (x * y) ^ i * (x + y) ^ (2 * n - 3 - 2 * i) := by
  refine ⟨fun i ↦ (-1) ^ i * (powerSumCoeff (2 * n - 3) i : ℤ), ?_, ?_⟩
  · intro i hi
    have hp := (powerSumCoeff_pos (2 * n - 3) i).2 (by omega)
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (by omega)
  · intro R _ x y
    rw [← sum_powerSumCoeff x y (2 * n - 3) (n - 1) (by omega)]
    apply Finset.sum_congr rfl
    intro i _
    rw [neg_pow (x * y) i]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    rw [← mul_assoc, mul_comm (powerSumCoeff (2 * n - 3) i : R) ((-1 : R) ^ i)]

end AbcDConjecture
