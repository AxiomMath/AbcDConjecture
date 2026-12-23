/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Polar.Moments
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring.RingNF

/-!
# Repeating rows preserves the moment conditions.
-/

public section
namespace AbcDConjecture.ABC.Polar

open Fintype

variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T] {A : I → J → ℤ}

lemma Moments.reindex (h : Moments A) (e : T ≃ I) : Moments (fun t ↦ A (e t)) where
  second v := by
    rw [card_congr e, ← h.second]
    exact e.sum_comp (fun i ↦ (∑ j, (A i j : ℝ) * v j) ^ 2)
  fourth v := by
    rw [card_congr e]
    exact (e.sum_comp (fun i ↦ (∑ j, (A i j : ℝ) * v j) ^ 4)).le.trans (h.fourth v)

lemma Moments.replicate (h : Moments A) : Moments (fun i : T × I ↦ A i.2) where
  second v := by
    rw [sum_prod_type]
    simp only [h.second, Finset.sum_const, Finset.card_univ, card_prod, nsmul_eq_mul,
      Nat.cast_mul]
    ring
  fourth v := by
    rw [sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, card_prod, nsmul_eq_mul, Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left (h.fourth v) (Nat.cast_nonneg (card T))).trans_eq ?_
    ring

end AbcDConjecture.ABC.Polar
