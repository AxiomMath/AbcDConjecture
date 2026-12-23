/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
import AbcDConjecture.Transcendence.Arith.Gauge.Basic
import AbcDConjecture.Transcendence.Arith.Gauge.Defs
import AbcDConjecture.Transcendence.Arith.Gauge.NF
import AbcDConjecture.Transcendence.Arith.Place.Budget
import AbcDConjecture.Transcendence.Arith.Place.Defs
import AbcDConjecture.Vojta.Unbounded.HigherAbc.CoordinateIndices
public import AbcDConjecture.Vojta.Unbounded.HigherAbc.ExceptionalDegree
import AbcDConjecture.Vojta.Unbounded.LinearForms.LocalLoss
public import AbcDConjecture.Vojta.Unbounded.LinearForms.UniformBound
import AbcDConjecture.Vojta.Unbounded.RadicalProperties
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Set.Finite.Range
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.Basic

/-! # Exceptional degree in absolute higher abc

The uniform linear forms estimate yields an absolute higher abc inequality with slope `1 + 1/N`
and an explicit computable bound on the degree of the exceptional polynomial.
-/

namespace AbcDConjecture.Vojta.Unbounded

open AbcDConjecture.Transcendence.Arith HigherAbc LinearForms
open Fintype (card)

private lemma exists_omitting_max_aux {K : Type} [Field K] [NumberField K] {n : ℕ}
    (a : Fin (n + 1) → K) :
    ∃ sel : Place K → Fin (n + 1),
      Gauge.mean (fun v => ∑ i, lam a v (skip (sel v) i)) =
        card (Fin (n + 1)) * projectiveHeight a := by
  -- Omitting a largest coordinate omits a zero loss at each place.
  choose sel hs using fun v : Place K => v.exists_eq_abvMax (Set.finite_range a)
  refine ⟨sel, (congrArg Gauge.mean (funext ?_)).trans (hasMean_sum_lam a).eq⟩
  intro v
  have hz : lam a v (sel v) = 0 := sub_eq_zero.mpr (congrArg Real.log (hs v).symm)
  rw [← sum_skip (lam a v) (sel v), hz, add_zero]

/-- The linear forms precision needed for slope `1 + 1/N` in absolute higher abc. -/
@[expose] public def HigherAbc.prec (n N : ℕ) : ℕ :=
  100 * n ^ 2 * (n + 1) * (N + 1)

variable {n : ℕ}

private lemma le_prec_aux (hn : 2 ≤ n) (N : ℕ) : 10 * n ≤ prec n N := by
  rw [prec, sq]
  calc
    10 * n ≤ 100 * (n * n) := Nat.mul_le_mul (by decide) (Nat.le_mul_of_pos_right _ (by omega))
    _ ≤ _ := (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos N))

private lemma absorb_factor_aux (hn : 2 ≤ n) {N : ℕ} (hN : 1 ≤ N) {h r C b : ℝ}
    (ineq : card (Fin (n + 1)) * h ≤ factor (Fin n) (Fin (n + 1)) (prec n N) * h + r + C * b) :
    h ≤ (1 + 1 / (N : ℝ)) * r + ((1 + 1 / (N : ℝ)) * C) * b := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let w := 1 + 1 / (N : ℝ)
  let f := factor (Fin n) (Fin (n + 1)) (prec n N)
  have hw : w * ((card (Fin (n + 1)) : ℝ) - f) = 1 := by
    simp only [w, f, factor, prec, Fintype.card_fin]
    push_cast
    field_simp
    ring1
  calc
    h = w * (((card (Fin (n + 1)) : ℝ) - f) * h) := by rw [← mul_assoc, hw, one_mul]
    _ ≤ w * (r + C * b) := by
      apply mul_le_mul_of_nonneg_left _ (add_nonneg zero_le_one (div_nonneg zero_le_one hN_pos.le))
      rw [sub_mul, sub_le_iff_le_add']
      simpa only [f, ← add_assoc] using ineq
    _ = _ := by rw [mul_add, mul_assoc]

/-- The uniform linear forms bound gives a computable exceptional degree in absolute higher abc. -/
public theorem computableExceptionalDegree_of_forms {d : ℕ → ℕ → ℕ → ℕ}
    (forms : UniformFormsBound d) (hn : 2 ≤ n) :
    ComputableExceptionalDegree n (fun N => d n (n + 1) (HigherAbc.prec n N)) := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  have : Nontrivial (Fin (n + 1)) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  choose M hM using transition (n := n)
  have hf := forms (Fin n) (Fin (n + 1))
  rw [Fintype.card_fin, Fintype.card_fin] at hf
  obtain ⟨dc, de⟩ := hf
  refine ⟨dc.comp (Primrec.nat_mul.comp (Primrec.const _) Primrec.succ).to_comp, ?_⟩
  intro N hN
  obtain ⟨P, hP, hom, bound⟩ :=
    de (Fin (n + 1)) skip (Fin.last n) M (prec n N) (by simpa using le_prec_aux hn N)
  refine ⟨P, hP, hom.totalDegree hP ▸ hom, hom.totalDegree_le, ?_⟩
  intro u hu
  obtain ⟨C, hC⟩ := bound u hu
  refine ⟨(1 + 1 / (N : ℝ)) * C, fun E _ _ a hsum ha hok => ?_⟩
  rw [skip_last] at hC
  obtain ⟨sel, hsel⟩ := exists_omitting_max_aux a
  have ineq := hC E a hok ha (fun k => hM k E a hsum) sel
  rw [hsel] at ineq
  rw [tupleHeight_eq]
  exact absorb_factor_aux hn hN ineq

end AbcDConjecture.Vojta.Unbounded
