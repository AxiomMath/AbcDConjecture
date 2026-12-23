/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Identities.PowerSumSpan
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import all AbcDConjecture.Identities.PowerSumSpan
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Cast.Lemmas

/-! # Geometric support of the Browkin–Brzeziński binary forms -/

open MvPolynomial

namespace AbcDConjecture.Threshold

/-- Common degree, absence of base points, and the exact three-point boundary. -/
public theorem binary_support (n : ℕ) (hn : 2 ≤ n)
    (γ : ℕ → ℤ) (hγ : ∀ i ≤ n - 2, γ i ≠ 0) :
    (∀ j, (browkinBrzezinskiForms n γ j).IsHomogeneous (2 * n - 3)) ∧
      ∀ {k : Type*} [Field k] [CharZero k] (z : Fin 2 → k), z ≠ 0 →
        (∃ j, aeval z (browkinBrzezinskiForms n γ j) ≠ 0) ∧
        ((∃ j, aeval z (browkinBrzezinskiForms n γ j) = 0) ↔
          z 0 = 0 ∨ z 1 = 0 ∨ z 0 + z 1 = 0) := by
  have hi (i : Fin (n - 1)) : (i : ℕ) ≤ n - 2 := by
    have := i.isLt
    omega
  have hdeg : 2 * n - 3 ≠ 0 := by omega
  have hexp (i : Fin (n - 1)) : 2 * n - 3 - 2 * (i : ℕ) ≠ 0 := by
    have := hi i
    omega
  constructor
  · intro j
    cases j with
    | inl j =>
      simpa only [browkinBrzezinskiForms] using isHomogeneous_X_pow (R := ℚ) j (2 * n - 3)
    | inr i =>
      have hX (j : Fin 2) := isHomogeneous_X (R := ℚ) j
      have hprod := ((hX 0).mul (hX 1)).pow (i : ℕ)
      have hsum := ((hX 0).add (hX 1)).pow (2 * n - 3 - 2 * (i : ℕ))
      have htotal : (1 + 1) * (i : ℕ) + 1 * (2 * n - 3 - 2 * (i : ℕ)) = 2 * n - 3 := by
        have := hi i
        omega
      simpa only [htotal, map_intCast, browkinBrzezinskiForms] using
        (((hprod.C_mul (γ i : ℚ)).mul hsum).neg)
  · intro k _ _ z hz
    have heval_left (j : Fin 2) :
        aeval z (browkinBrzezinskiForms n γ (.inl j)) = z j ^ (2 * n - 3) := by
      simp only [browkinBrzezinskiForms, map_pow, aeval_X]
    have heval_right (i : Fin (n - 1)) :
        aeval z (browkinBrzezinskiForms n γ (.inr i)) =
          -((γ i : k) * (z 0 * z 1) ^ (i : ℕ) * (z 0 + z 1) ^ (2 * n - 3 - 2 * (i : ℕ))) := by
      simp only [browkinBrzezinskiForms, map_neg, map_mul, map_intCast, map_pow, map_add, aeval_X]
    constructor
    · by_contra! h
      apply hz
      funext j
      have hj := h (.inl j)
      rwa [heval_left, pow_eq_zero_iff hdeg] at hj
    · constructor
      · rintro ⟨j, hj⟩
        by_contra! h
        obtain ⟨h0, h1, hs⟩ := h
        cases j with
        | inl j =>
          rw [heval_left, pow_eq_zero_iff hdeg] at hj
          by_cases hj0 : j = 0
          · exact h0 (hj0 ▸ hj)
          · exact h1 (Fin.eq_one_of_ne_zero j hj0 ▸ hj)
        | inr i =>
          have hγi : (γ i : k) ≠ 0 := Int.cast_ne_zero.mpr (hγ i (hi i))
          rw [heval_right] at hj
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hγi (pow_ne_zero _ (mul_ne_zero h0 h1)))
            (pow_ne_zero _ hs)) hj
      · rintro (h0 | h1 | hs)
        · exact ⟨.inl 0, (heval_left 0).trans ((pow_eq_zero_iff hdeg).mpr h0)⟩
        · exact ⟨.inl 1, (heval_left 1).trans ((pow_eq_zero_iff hdeg).mpr h1)⟩
        · let i₀ : Fin (n - 1) := ⟨0, by omega⟩
          refine ⟨.inr i₀, ?_⟩
          rw [heval_right, hs, zero_pow (hexp i₀), mul_zero, neg_zero]

end AbcDConjecture.Threshold
