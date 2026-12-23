/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.Partial
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finsupp.Single
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring.RingNF

/-! # Remark 8.1: a common factor with only one affine rational solution -/

namespace AbcDConjecture.Sparse

open MvPolynomial

/-- Remark 8.1. A nonconstant common factor of complementary partial sums need not give
infinitely many rational zeros. -/
public theorem affine_common_factor_single_zero :
    let x := X (R := ℤ) (0 : Fin 1)
    let L := x ^ 3 - 1
    let f := L ^ 3
    ∃ I J : Finset (Fin 1 →₀ ℕ), I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧ I ∪ J = f.support ∧
      partialForm f I = x ^ 9 - 1 ∧ partialForm f J = -3 * x ^ 3 * (x ^ 3 - 1) ∧
      L.totalDegree = 3 ∧ L ∣ partialForm f I ∧ L ∣ partialForm f J ∧
      ∀ t : ℚ, (eval₂ (Int.castRingHom ℚ) (fun _ ↦ t) f = 0 ↔ t = 1) ∧
        (eval₂ (Int.castRingHom ℚ) (fun _ ↦ t) (partialForm f I) = 0 ∧
          eval₂ (Int.castRingHom ℚ) (fun _ ↦ t) (partialForm f J) = 0 ↔ t = 1) := by
  classical
  intro x L f
  let e : ℕ → (Fin 1 →₀ ℕ) := Finsupp.single 0
  have he {m n : ℕ} : e m = e n ↔ m = n := (Finsupp.single_injective 0).eq_iff
  have hm (n : ℕ) (z : ℤ) : monomial (e n) z = C z * x ^ n := by
    simpa [e, x] using (monomial_add_single (s := 0) (n := (0 : Fin 1)) (e := n) (a := z))
  have hsum : f = monomial (e 9) 1 + monomial (e 6) (-3) +
      monomial (e 3) 3 + monomial (e 0) (-1) := by
    simp only [hm, map_one, one_mul, map_neg, map_ofNat, pow_zero, mul_one]
    dsimp only [f, L]
    ring
  have hc (a : Fin 1 →₀ ℕ) : f.coeff a =
      (if a = e 9 then 1 else 0) + (if a = e 6 then -3 else 0) +
      (if a = e 3 then 3 else 0) + (if a = e 0 then -1 else 0) := by
    rw [hsum, ← coeffAddMonoidHom_apply]
    simp only [map_add, coeffAddMonoidHom_apply, coeff_monomial, eq_comm]
  let I : Finset (Fin 1 →₀ ℕ) := {e 9, e 0}
  let J : Finset (Fin 1 →₀ ℕ) := {e 6, e 3}
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_left]
    simp only [I, J, Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl) <;> norm_num [he]
  have hs : I ∪ J = f.support := by
    ext a
    simp only [I, J, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_support_iff, hc]
    rcases eq_or_ne a (e 9) with rfl | h9
    · norm_num [he]
    rcases eq_or_ne a (e 6) with rfl | h6
    · norm_num [he]
    rcases eq_or_ne a (e 3) with rfl | h3
    · norm_num [he]
    rcases eq_or_ne a (e 0) with rfl | h0
    · norm_num [he]
    · simp [h9, h6, h3, h0]
  have hI : partialForm f I = x ^ 9 - 1 := by
    have h : e 9 ∉ ({e 0} : Finset _) := by norm_num [he]
    rw [show I = {e 9, e 0} from rfl, partialForm, Finset.sum_insert h, Finset.sum_singleton]
    have h9 : f.coeff (e 9) = 1 := by norm_num [hc, he]
    have h0 : f.coeff (e 0) = -1 := by norm_num [hc, he]
    rw [h9, h0]
    simp [hm, sub_eq_add_neg]
  have hJ : partialForm f J = -3 * x ^ 3 * (x ^ 3 - 1) := by
    have h : e 6 ∉ ({e 3} : Finset _) := by norm_num [he]
    rw [show J = {e 6, e 3} from rfl, partialForm, Finset.sum_insert h, Finset.sum_singleton]
    have h6 : f.coeff (e 6) = -3 := by norm_num [hc, he]
    have h3 : f.coeff (e 3) = 3 := by norm_num [hc, he]
    rw [h6, h3]
    simp only [hm, map_neg, map_ofNat]
    ring
  have hdeg : L.totalDegree = 3 := by
    dsimp only [L, x]
    rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt, totalDegree_X_pow]
    simp
  refine ⟨I, J, ⟨e 9, by simp [I]⟩, ⟨e 6, by simp [J]⟩, hdisj, hs, hI, hJ, hdeg, ?_, ?_, ?_⟩
  · refine ⟨x ^ 6 + x ^ 3 + 1, ?_⟩
    rw [hI]
    dsimp only [L]
    ring
  · refine ⟨-3 * x ^ 3, ?_⟩
    rw [hJ, ← mul_comm L]
  · intro t
    have hf : eval₂ (Int.castRingHom ℚ) (fun _ ↦ t) f = 0 ↔ t = 1 := by
      simp only [f, L, x, eval₂_pow, eval₂_sub, eval₂_X, eval₂_one,
        pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0), sub_eq_zero]
      simpa only [one_pow] using (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow_inj (a := t) (b := 1)
    refine ⟨hf, ?_⟩
    constructor
    · rintro ⟨hi, hj⟩
      apply hf.mp
      have hadd : partialForm f I + partialForm f J = f := by
        rw [partialForm, partialForm, ← Finset.sum_union hdisj, hs, support_sum_monomial_coeff]
      rw [← hadd, eval₂_add, hi, hj, add_zero]
    · rintro rfl
      simp [hI, hJ, x]

end AbcDConjecture.Sparse
