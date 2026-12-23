/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Positivity

/-! # The obstruction to a real eighth-power identity -/

namespace AbcDConjecture

/-- Four real polynomials of the form `rᵢ² xᵢ⁸` with linear `rᵢ` and positive-degree `xᵢ`
cannot sum to zero. -/
public theorem sum_sq_mul_pow_eight_ne_zero (r x : Fin 4 → Polynomial ℝ) {δ : ℕ}
    (hδ : 0 < δ) (hr : ∀ i, (r i).natDegree = 1) (hx : ∀ i, (x i).natDegree = δ) :
    ∑ i, (r i) ^ 2 * (x i) ^ 8 ≠ 0 := by
  have hr₀ : r 0 ≠ 0 := by
    intro h
    simpa [h] using hr 0
  have hx₀ : x 0 ≠ 0 := by
    intro h
    have hdeg := hx 0
    simp only [h, Polynomial.natDegree_zero] at hdeg
    omega
  have hprod := mul_ne_zero hr₀ hx₀
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (r 0 * x 0).eval t ≠ 0 := by
    by_contra! h
    exact hprod (Polynomial.funext fun t ↦ by simpa using h t)
  simp only [Polynomial.eval_mul, mul_ne_zero_iff] at ht
  intro hsum
  have hz := congrArg (Polynomial.eval t) hsum
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_zero] at hz
  have hle := Finset.single_le_sum (f := fun i ↦ ((r i).eval t) ^ 2 * ((x i).eval t) ^ 8)
    (fun _ _ ↦ by positivity) (Finset.mem_univ (0 : Fin 4))
  rw [hz] at hle
  exact (not_lt_of_ge hle) (mul_pos (sq_pos_of_ne_zero ht.1) ((show Even 8 by decide).pow_pos ht.2))

end AbcDConjecture
