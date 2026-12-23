/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Rational expressions on a double cover of the affine line -/

namespace AbcDConjecture.Corvaja

open Polynomial
open scoped IntermediateField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {t s : F}

private theorem eval_mem_simple (t : F) (p : k[X]) : aeval t p ∈ k⟮t⟯ :=
  (IntermediateField.mem_adjoin_simple_iff k _).mpr ⟨p, 1, by simp⟩

/-- Independence of the two polynomial coordinates on a quadratic chart. -/
public theorem chart_eq_zero_iff (ht : Transcendental k t) (hs : s ∉ k⟮t⟯) (p q : k[X]) :
    aeval t p + aeval t q * s = 0 ↔ p = 0 ∧ q = 0 := by
  have inj := transcendental_iff_injective.mp ht
  constructor
  · intro h
    by_cases hq : q = 0
    · exact ⟨inj (by simpa [hq] using h), hq⟩
    have hqt : aeval t q ≠ 0 := fun e ↦ hq (inj (e.trans (map_zero _).symm))
    have he : s = -aeval t p / aeval t q := by
      apply (eq_div_iff hqt).2
      linear_combination h
    exact False.elim (hs (he ▸ k⟮t⟯.div_mem (k⟮t⟯.neg_mem (eval_mem_simple t p))
      (eval_mem_simple t q)))
  · rintro ⟨rfl, rfl⟩
    simp

/-- Every element in a quadratic chart admits polynomial numerator coordinates with a
  common nonzero univariate denominator. -/
public theorem exists_chart_fraction (B : k[X]) (hr : s ^ 2 = aeval t B) (ht : Transcendental k t)
    (hs : s ∉ k⟮t⟯) (hgen : k⟮t, s⟯ = ⊤) (w : F) :
    ∃ p q d : k[X], d ≠ 0 ∧ w = (aeval t p + aeval t q * s) / aeval t d := by
  have hd {d : k[X]} (hd : d ≠ 0) : aeval t d ≠ 0 :=
    fun e ↦ hd ((transcendental_iff_injective.mp ht) (e.trans (map_zero _).symm))
  have hw : w ∈ k⟮t, s⟯ := by rw [hgen]; trivial
  induction hw using IntermediateField.adjoin_induction with
  | mem w hw =>
    rcases hw with rfl | h
    · exact ⟨X, 0, 1, one_ne_zero, by simp⟩
    · obtain rfl : w = s := h
      exact ⟨0, 1, 1, one_ne_zero, by simp⟩
  | algebraMap c => exact ⟨C c, 0, 1, one_ne_zero, by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨p, q, d, h, rfl⟩ := ih
    obtain ⟨p', q', d', h', rfl⟩ := jh
    refine ⟨p * d' + p' * d, q * d' + q' * d, d * d', mul_ne_zero h h', ?_⟩
    simp only [map_add, map_mul]
    field_simp [hd h, hd h']
    ring
  | mul x y _ _ ih jh =>
    obtain ⟨p, q, d, h, rfl⟩ := ih
    obtain ⟨p', q', d', h', rfl⟩ := jh
    refine ⟨p * p' + q * q' * B, p * q' + q * p', d * d', mul_ne_zero h h', ?_⟩
    simp only [map_add, map_mul, ← hr]
    field_simp [hd h, hd h']
    ring
  | inv x _ ih =>
    obtain ⟨p, q, d, h, rfl⟩ := ih
    by_cases hz : p = 0 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := hz
      exact ⟨0, 0, 1, one_ne_zero, by simp⟩
    have hn := mt (chart_eq_zero_iff ht hs p q).mp hz
    have hm : aeval t p + aeval t (-q) * s ≠ 0 := by
      rw [ne_eq, chart_eq_zero_iff ht hs p (-q), neg_eq_zero]
      exact hz
    have hnrm : aeval t (p ^ 2 - q ^ 2 * B) ≠ 0 := by
      convert mul_ne_zero hn hm using 1
      simp only [map_sub, map_mul, map_pow, map_neg, ← hr]
      ring
    refine ⟨d * p, -(d * q), p ^ 2 - q ^ 2 * B, fun e ↦ hnrm (by rw [e, map_zero]), ?_⟩
    rw [inv_div, div_eq_div_iff hn hnrm]
    simp only [map_sub, map_mul, map_pow, map_neg, ← hr]
    ring

end AbcDConjecture.Corvaja
