/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Cost.MarkedTensor
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Abstract
public import AbcDConjecture.Transcendence.Tensor.Layout
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
import AbcDConjecture.ExtendedRiemannHypothesis.Price.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

/-!
# Price inequalities for marked tensors

A bound on the total increment gives a position with small price increment. The distinguished
factor controls the entrywise absolute values, and a single local restriction bounds the price.
-/

namespace AbcDConjecture.ABC.Cost

open AbcDConjecture.Transcendence.Tensor
open AbcDConjecture.ExtendedRiemannHypothesis
open Finset
open Real (exp)

/-- A bounded total increase over a long interval yields one small increment. -/
public lemma markedTensor_pigeonhole {x : ℝ} {N : ℕ}
    (hx : 1 ≤ x) (hN : exp (1000 * x) ≤ N)
    (f : ℕ → ℝ) (hf : f N - f 1 ≤ 100 * x) :
    ∃ i : Fin N, 1 ≤ i.val ∧
      ∀ k : ℝ, 0 ≤ k → k ≤ 2 * exp (100 * x) →
      k * f (i.val + 1) ≤ k * f i.val + 1 := by
  have hnx : (1 : ℝ) < N := lt_of_lt_of_le
    ((lt_add_of_pos_left _ (by linarith : 0 < 1000 * x)).trans_le (Real.add_one_le_exp _))
    hN
  have hn : 1 < N := by exact_mod_cast hnx
  have hxp : 1 ≤ exp (100 * x) := Real.one_le_exp (by linarith)
  have h : (∑ i ∈ Ico 1 N, 2 * exp (100 * x) * (f (i + 1) - f i)) ≤
      ∑ _i ∈ Ico 1 N, (1 : ℝ) := by
    rw [← mul_sum, sum_Ico_sub _ hn.le, sum_const, Nat.card_Ico, nsmul_eq_mul,
      mul_one, Nat.cast_sub hn.le, Nat.cast_one]
    calc
      _ ≤ 2 * exp (100 * x) * (100 * x) := by gcongr
      _ = (200 * x + 1) * exp (100 * x) - exp (100 * x) := by ring
      _ ≤ exp (900 * x) * exp (100 * x) - 1 := by
        gcongr
        exact le_trans (by linarith) (Real.add_one_le_exp _)
      _ ≤ _ := by
        rw [← Real.exp_add, show 900 * x + 100 * x = 1000 * x by ring]
        gcongr
  obtain ⟨i, hi, hstep⟩ := exists_le_of_sum_le (nonempty_Ico.mpr hn) h
  obtain ⟨hip, hin⟩ := mem_Ico.mp hi
  refine ⟨⟨i, hin⟩, hip, fun k hk hku => ?_⟩
  rw [← sub_le_iff_le_add', ← mul_sub]
  rcases le_total 0 (f (i + 1) - f i) with hpos | hneg
  · exact (mul_le_mul_of_nonneg_right hku hpos).trans hstep
  · exact (mul_nonpos_of_nonneg_of_nonpos hk hneg).trans zero_le_one

variable {K X : Type} [Field K]

/-- Multiplicative absolute-value bound on a marked tensor entry:
the single distinguished factor plus at most `m` old factors. -/
public lemma markedTensor_abv {v : AbsoluteValue K ℝ} (m : ℕ) {U C : X → K} {e c : ℝ}
    (he : 0 ≤ e) (hU : ∀ x, v (U x) ≤ exp e)
    (hC : ∀ x, v (C x) ≤ exp c) (z : Fin m × (Fin m → X)) :
    v (markedTensor m U C z) ≤ exp (c + m * e) := by
  rcases z with ⟨k,x⟩
  rw [markedTensor_eq_mul_prod_erase, map_mul, map_prod, Real.exp_add]
  refine mul_le_mul (hC _) ?_ (prod_nonneg fun _ _ => v.nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ ∏ _j ∈ univ.erase k, exp e :=
      prod_le_prod₀ (fun _ _ => v.nonneg _) (fun _ _ => hU _)
    _ = exp ((univ.erase k).card * e) := by rw [prod_const, Real.exp_nat_mul]
    _ ≤ _ := by
      gcongr
      exact (card_erase_le ..).trans_eq (by simp)

/-- If both available factors can be selected from a common tensor
by a *single* local pull, using a binary flag at the tagged site,
then a marked tensor costs no more than m copies of that tensor.
Here `true` selects the distinguished factor.
-/
public lemma markedTensor_price_le {S : Type} {v : AbsoluteValue K ℝ} [Finite X]
    (H : FlexPrice S v) (m : ℕ) (L : Layout S X) (M : S)
    (T U C : X → K) (f : Bool × X → X)
    (hf : ((Layout.atom M Bool).prod L).Local L f)
    (hU : ∀ x, U x = T (f (false, x)))
    (hC : ∀ x, C x = T (f (true, x))) :
    H.val (wave L M m) (markedTensor m U C) ≤ ↑((m : ℝ) * H.real L T) := by
  calc
    _ ≤ H.val (L.pow m) (tpow T m) := by
      refine H.val_le_of_pull (f := fun (k,x) j => f (decide (j = k), x j)) ?_ ?_
      · rintro a ⟨k,x⟩ ⟨k',x'⟩ ⟨hk,hx⟩ j
        exact hf a ⟨fun e => congrArg (fun i => decide (j = i)) (hk e), hx j⟩
      · rintro ⟨k,x⟩
        exact prod_congr rfl (fun j _ => by
          by_cases hj : j = k <;> simp [hj, hU, hC])
    _ = m • H.val L T := H.val_tpow L T m
    _ ≤ _ := by
      rw [← nsmul_eq_mul, WithBot.coe_nsmul]
      exact nsmul_le_nsmul_right (H.val_le_real L T) m

end AbcDConjecture.ABC.Cost
