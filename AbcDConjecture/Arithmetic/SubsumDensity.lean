/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Coordinate
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Rat.Defs

/-! # Polynomial density of the integral points on a subsum hyperplane -/

namespace AbcDConjecture.Arithmetic

open MvPolynomial

private theorem sum_block {n : ℕ} {A : Type*} [AddCommMonoid A]
    (I : Finset (Fin (n + 1))) (x : Fin (n + 1) → A) :
    ∑ i ∈ I, x i = (if 0 ∈ I then x 0 else 0) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.succ ∈ I), x i.succ := by
  conv_lhs => rw [← Finset.univ_inter I, ← Finset.filter_mem_eq_inter]
  rw [Finset.sum_filter, Fin.sum_univ_succ, ← Finset.sum_filter]

private theorem eq_zero_of_int_evals {σ : Type*} [Finite σ] (p : MvPolynomial σ ℚ)
    (h : ∀ a : σ → ℤ, eval (fun i ↦ (a i : ℚ)) p = 0) : p = 0 := by
  classical
  let e : ℕ ↪ ℚ := ⟨fun m ↦ (m : ℚ), Rat.natCast_injective⟩
  let S (i : σ) := (Finset.range (p.degreeOf i + 1)).map e
  apply eq_zero_of_eval_zero_at_prod_finset p S
  · intro i
    simp [S]
  · intro x hx
    have hx' (i : σ) : ∃ m : ℕ, (m : ℚ) = x i := by
      obtain ⟨m, _, hm⟩ := Finset.mem_map.mp (hx i)
      exact ⟨m, hm⟩
    choose a ha using hx'
    simpa only [Int.cast_natCast, ha] using h (fun i ↦ (a i : ℤ))

private theorem sum_X_ne_zero {σ : Type*} (s : Finset σ) (hs : s.Nonempty) :
    (∑ i ∈ s, (X i : MvPolynomial σ ℚ)) ≠ 0 := by
  intro h
  have he := congrArg (eval (fun _ : σ ↦ (1 : ℚ))) h
  simp [map_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_ne_zero.mpr hs] at he

/-- A substitution that fixes each variable modulo `D` fixes every polynomial modulo `D`. -/
private theorem dvd_sub_bind₁ {σ : Type*} (D : MvPolynomial σ ℚ)
    (f : σ → MvPolynomial σ ℚ) (hf : ∀ i, D ∣ X i - f i) (p : MvPolynomial σ ℚ) :
    D ∣ p - bind₁ f p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, bind₁_X_right]
    calc
      D ∣ (p - bind₁ f p) * X i + bind₁ f p * (X i - f i) :=
        dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (hf i) _)
      _ = p * X i - bind₁ f p * f i := by
        rw [sub_mul, mul_sub, sub_add_sub_cancel]

private theorem subsum_dvd_of_vanishing_of_zero_notMem
    {n : ℕ} (I : Finset (Fin (n + 1))) (hI : 2 ≤ I.card) (hJ : 2 ≤ Iᶜ.card)
    (h0 : 0 ∉ I) (P : MvPolynomial (Fin n) ℚ)
    (h : ∀ x : Fin (n + 1) → ℤ, (∀ i, x i ≠ 0) → (∑ i ∈ I, x i) = 0 →
      (∑ i ∈ Iᶜ, x i) = 0 → eval (fun i ↦ (x i.succ : ℚ)) P = 0) :
    (∑ i ∈ I, zeroSumCoord ℚ n i) ∣ P := by
  classical
  let S := Finset.univ.filter (fun i : Fin n ↦ i.succ ∈ I)
  let T := Finset.univ.filter (fun i : Fin n ↦ i.succ ∈ Iᶜ)
  have h0' : 0 ∈ Iᶜ := Finset.mem_compl.mpr h0
  have hScard : I.card = S.card := by
    simpa [S, Finset.filter_mem_eq_inter, h0] using Fin.card_filter_univ_succ (· ∈ I)
  have hTcard : Iᶜ.card = T.card + 1 := by
    simpa only [T, Finset.filter_mem_eq_inter, Finset.univ_inter, ite_eq_left h0'] using
      Fin.card_filter_univ_succ (· ∈ Iᶜ)
  obtain ⟨j, hj⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS : (S.erase j).Nonempty := by
    have := Finset.card_erase_add_one hj
    exact Finset.card_pos.mp (by omega)
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  have hjT : j ∉ T := by
    simpa [S, T] using hj
  -- Eliminate `j` and `0`, one coordinate in each block.
  let F (i : Fin n) : MvPolynomial (Fin n) ℚ :=
    if i = j then -(∑ k ∈ S.erase j, X k) else X i
  let Q : Fin (n + 1) → MvPolynomial (Fin n) ℚ := Fin.cases (-(∑ k ∈ T, X k)) F
  let U := ∏ i, Q i
  let R := bind₁ F P
  have hU : U ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simpa [Q] using sum_X_ne_zero T hT
    · by_cases hk : k = j
      · simpa [Q, F, hk] using sum_X_ne_zero (S.erase j) hS
      · simp [Q, F, hk]
  -- Multiplication by `U` makes the vanishing hold even when a coordinate is zero.
  have hUR : U * R = 0 := by
    apply eq_zero_of_int_evals
    intro a
    let y : Fin n → ℚ := fun i ↦ a i
    let w (i : Fin n) : ℤ := if i = j then -(∑ k ∈ S.erase j, a k) else a i
    let x : Fin (n + 1) → ℤ := Fin.cases (-(∑ k ∈ T, a k)) w
    change eval y (U * R) = 0
    have hQ (i : Fin (n + 1)) : eval y (Q i) = (x i : ℚ) := by
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp [Q, x, y, map_sum, Int.cast_sum]
      · by_cases hk : k = j <;> simp [Q, F, x, w, y, hk, map_sum, Int.cast_sum]
    have hxI : ∑ i ∈ I, x i = 0 := by
      rw [sum_block, ite_eq_right h0, zero_add]
      change ∑ i ∈ S, w i = 0
      rw [← Finset.add_sum_erase _ _ hj]
      have hw : ∑ i ∈ S.erase j, w i = ∑ i ∈ S.erase j, a i := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [w, (Finset.mem_erase.mp hi).1]
      simp [w, hw]
    have hxJ : ∑ i ∈ Iᶜ, x i = 0 := by
      rw [sum_block, ite_eq_left h0']
      change -(∑ i ∈ T, a i) + ∑ i ∈ T, w i = 0
      have hw : ∑ i ∈ T, w i = ∑ i ∈ T, a i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hij : i ≠ j := fun hij ↦ hjT (hij ▸ hi)
        simp [w, hij]
      rw [hw, neg_add_cancel]
    rw [map_mul]
    by_cases hu : eval y U = 0
    · rw [hu, zero_mul]
    have hx (i : Fin (n + 1)) : x i ≠ 0 := by
      have hu' : ∏ i, eval y (Q i) ≠ 0 := by simpa only [U, map_prod] using hu
      have hi := Finset.prod_ne_zero_iff.mp hu' i (Finset.mem_univ i)
      intro hxi
      exact hi (by simp [hQ, hxi])
    have hR : eval y R = 0 := by
      have he : eval y R = eval (fun i ↦ eval y (F i)) P := by
        simpa only [R, aeval_eq_eval] using aeval_bind₁ y F P
      have hF (i : Fin n) : eval y (F i) = (x i.succ : ℚ) := hQ i.succ
      rw [he]
      simpa only [hF] using h x hx hxI hxJ
    rw [hR, mul_zero]
  have hR : R = 0 := (mul_eq_zero.mp hUR).resolve_left hU
  rw [sum_block, ite_eq_right h0, zero_add]
  simp only [zeroSumCoord_succ]
  suffices (∑ i ∈ S, X i) ∣ P - R by simpa only [hR, sub_zero] using this
  apply dvd_sub_bind₁
  intro i
  by_cases hi : i = j
  · subst i
    simp only [F, ite_true, sub_neg_eq_add, Finset.add_sum_erase _ _ hj, dvd_refl]
  · simp [F, hi]

/-- Vanishing on integral two-block relations off all coordinate planes forces divisibility
by the block equation in the coordinates on the zero-sum space. -/
public theorem subsum_dvd_of_vanishing
    {n : ℕ} (I : Finset (Fin (n + 1))) (hI : 2 ≤ I.card) (hJ : 2 ≤ Iᶜ.card)
    (P : MvPolynomial (Fin n) ℚ)
    (h : ∀ x : Fin (n + 1) → ℤ, (∀ i, x i ≠ 0) → (∑ i ∈ I, x i) = 0 →
      (∑ i ∈ Iᶜ, x i) = 0 → MvPolynomial.eval (fun i ↦ (x i.succ : ℚ)) P = 0) :
    (∑ i ∈ I, zeroSumCoord ℚ n i) ∣ P := by
  by_cases h0 : 0 ∈ I
  · have hc : (∑ i ∈ I, zeroSumCoord ℚ n i) + ∑ i ∈ Iᶜ, zeroSumCoord ℚ n i = 0 := by
      rw [Finset.sum_add_sum_compl, Fin.sum_univ_succ]
      simp
    rw [eq_neg_of_add_eq_zero_left hc, neg_dvd]
    apply subsum_dvd_of_vanishing_of_zero_notMem Iᶜ hJ (by simpa using hI)
      (by simpa using h0) P
    intro x hx hxJ hxI
    exact h x hx (by simpa only [compl_compl] using hxI) hxJ
  · exact subsum_dvd_of_vanishing_of_zero_notMem I hI hJ h0 P h

end AbcDConjecture.Arithmetic
