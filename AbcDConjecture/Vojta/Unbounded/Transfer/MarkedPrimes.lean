/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Gauge.NF
public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.LocalPenalty
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Basic
import AbcDConjecture.Transcendence.Arith.AlgHeight.Operations
import AbcDConjecture.Transcendence.Arith.Gauge.Basic
import AbcDConjecture.Transcendence.Arith.Gauge.Minkowski
import AbcDConjecture.Transcendence.Arith.Gauge.NFLaws
import AbcDConjecture.Transcendence.Arith.Place.Product
import AbcDConjecture.Transcendence.Arith.Place.RelativeLemmas
import AbcDConjecture.Transcendence.Arith.Place.Value
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Ramification
import AbcDConjecture.Vojta.Geometry.ArithmeticLimit.Construction
import AbcDConjecture.Vojta.Geometry.ArithmeticLimit.Density
import AbcDConjecture.Vojta.Unbounded.RamificationMean
import AbcDConjecture.Vojta.Unbounded.Transfer.LimitingCount
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Marking primes in the base field

A finite family of tests upstairs specifies the base primes at which a marker must have
valuation one. The relative degree and the heights bound the total price of these primes;
inhomogeneous approximation constructs the marker at the expense of one base-field loss.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Transfer

open AbcDConjecture.Transcendence.Arith AbcDConjecture.Vojta.Geometry Function Real
open AbcDConjecture.Transcendence.Arith.Gauge
open Module (finrank)
open NumberField (absLogHeight₁)

variable {N I : Type} [Field N] [NumberField N]

private lemma hasMean_abs_log (x : N) :
    HasMean (fun w : Place N => |log (w.abv x)|) (2 * absLogHeight₁ x) :=
  ⟨(hasMean_log x).light.abs, ArithmeticLimit.abs_log_sum _⟩

private lemma ht_le {x : N} {f : Place N → ℝ} {H} (hf : HasMean f H)
    (h0 : ∀ v, 0 ≤ f v) (h : ∀ v, log (v.abv x) ≤ f v) :
    absLogHeight₁ x ≤ H := by
  have hh := (hasMean_abs_log x).add (hasMean_log x)
  have : 2 * absLogHeight₁ x + 0 ≤ 2 * H := by
    refine hh.le (hf.const_mul 2) fun v => ?_
    change |log (v.abv x)| + log (v.abv x) ≤ 2 * f v
    cases le_total 0 (log (v.abv x)) with
    | inl hn => rw [abs_of_nonneg hn, ← two_mul]; gcongr; exact h v
    | inr hn => rw [abs_of_nonpos hn, neg_add_cancel]; exact mul_nonneg (by norm_num) (h0 v)
  linarith

private lemma finite_of_step_ne {v : Place N} (h : ArithmeticJacobian.step v ≠ 0) : ¬ v.IsInf := by
  cases v with
  | fin _ => simp
  | inf _ => exact (h rfl).elim

/-- Approximate inverse uniformizers, then invert. -/
private lemma mark {m : Place N → ℝ} (hl : Light m)
    (hm : ∀ v, m v ≠ 0 → m v = ArithmeticJacobian.step v) :
    ∃ r : N, absLogHeight₁ r ≤ fieldLoss N + mean m ∧
      ∀ v, m v ≠ 0 → log (v.abv r) = -ArithmeticJacobian.step v := by
  have target (v : Place N) : ∃ x : N,
      (m v = 0 → x = 0) ∧ (m v ≠ 0 → v.abv x = exp (ArithmeticJacobian.step v)) := by
    by_cases hn : m v = 0
    · exact ⟨0, fun _ => rfl, fun he => (he hn).elim⟩
    cases v with
    | inf _ => exact (hn (hm _ hn)).elim
    | fin w =>
      obtain ⟨x, hx⟩ := w.exists_abv_eq_step_zpow 1
      rw [zpow_one] at hx
      refine ⟨x, fun he => (hn he).elim, fun _ => ?_⟩
      rw [ArithmeticJacobian.step_eq_log, exp_log w.step_pos]
      exact hx
  choose c hc hc' using target
  have ha := hasMean_arch (P := Place N) (fieldLoss N)
  have := ScalarCover.assemblyStep.{0}
  obtain ⟨x, hx, hb⟩ := ScalarCover.cover ha.light
    (fun w hw => ⟨1, by rw [arch_eq_zero hw, exp_zero, map_one]⟩) ha.eq.ge c
    ((show HasFiniteSupport m from hl).subset fun v hv h => hv (hc v h))
  have he (v : Place N) (hn : m v ≠ 0) : log (v.abv x) = ArithmeticJacobian.step v := by
    have hn' : ArithmeticJacobian.step v ≠ 0 := hm v hn ▸ hn
    have hf := finite_of_step_ne hn'
    have ht : v.abv (x - c v) < v.abv (c v) := by
      apply (hb v).trans_lt
      rw [arch_eq_zero hf, hc' v hn]
      exact exp_lt_exp.mpr (lt_of_le_of_ne (ArithmeticJacobian.step_nonneg _) (Ne.symm hn'))
    have hu := (v.isNonarchimedean hf).add_eq_right_of_lt (map_neg_eq_map v.abv) ht
    rw [sub_add_cancel, hc' v hn] at hu
    rw [hu, log_exp]
  refine ⟨x⁻¹, ?_, fun v hn => by rw [map_inv₀, log_inv, he v hn]⟩
  rw [height_inv]
  have ha0 (v : Place N) := arch_nonneg v ((by norm_num : (0 : ℝ) ≤ 100).trans (fieldLoss_ge N))
  refine ht_le (ha.add hl.hasMean) (fun v => add_nonneg (ha0 v) ?_) (fun v => ?_)
  · by_cases hn : m v = 0
    · exact hn.ge
    · exact (hm v hn).ge.trans' (ArithmeticJacobian.step_nonneg _)
  · by_cases hn : m v = 0
    · have hh := hb v
      rw [hc v hn, sub_zero] at hh
      rw [hn, add_zero]
      exact (log_le_iff_le_exp (v.abv.pos hx)).mpr hh
    · rw [he v hn, hm v hn]
      exact le_add_of_nonneg_left (ha0 v)

variable (B : Type) [Field B] [NumberField B] [Algebra B N]

private lemma weighted_step {w : Place N} {v : Place B} (hw : w.comap (algebraMap B N) = v) :
    v.weight * ArithmeticJacobian.step v ≤
      w.weight * (finrank B N * ArithmeticJacobian.step w) := by
  subst v
  cases w with
  | inf _ =>
    change _ * (0 : ℝ) ≤ _ * (_ * (0 : ℝ))
    simp
  | fin w =>
    rw [step_comap_fin, mul_left_comm, ← mul_assoc, ← mul_assoc,
      mul_comm (Place.weight (.fin w)), ← Place.mul_relDeg_weight rfl, FinPlace.relDeg_fin]
    apply mul_le_mul_of_nonneg_right _ (ArithmeticJacobian.step_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Place.weight_pos _).le
    exact_mod_cast Nat.le_mul_of_pos_right _ (w.relF_pos _)

private lemma pay {f : Place B → ℝ} (hf : ∀ v, 0 ≤ f v)
    {g : Place N → ℝ} {H} (hg : HasMean g H) (hg0 : ∀ w, 0 ≤ g w)
    (h : ∀ v : Place B, ∃ w : Place N, w.comap (algebraMap B N) = v ∧
      v.weight * f v ≤ w.weight * g w) :
    Light f ∧ mean f ≤ H := by
  choose e he hpay using h
  have sg : HasFiniteSupport g := hg.light
  have sf : HasFiniteSupport f := by
    apply (sg.image (Place.comap (algebraMap B N))).subset
    intro v hv
    have hp : 0 < v.weight * f v := mul_pos v.weight_pos (lt_of_le_of_ne (hf v) (Ne.symm hv))
    exact ⟨e v, right_ne_zero_of_mul (hp.trans_le (hpay v)).ne', he v⟩
  refine ⟨sf, ?_⟩
  have sf' : HasFiniteSupport (fun v : Place B => v.weight * f v) := sf.mul_right _
  have sg' : HasFiniteSupport (fun w : Place N => w.weight * g w) := sg.mul_right _
  rw [← hg.eq, mean_place, mean_place, ← tsum_eq_finsum (L := .unconditional _) sf',
    ← tsum_eq_finsum (L := .unconditional _) sg']
  exact Summable.tsum_le_tsum_of_inj e (LeftInverse.injective he)
    (fun w _ => mul_nonneg w.weight_pos.le (hg0 w)) hpay
    (summable_of_hasFiniteSupport sf')
    (summable_of_hasFiniteSupport sg')

/-- A marker has valuation one at each finite base place where a nonzero test fails to be
a unit at some place upstairs. -/
@[expose] public def Marks (r : B) (x : I → N) : Prop :=
  ∀ (w : Place N) (i : I), x i ≠ 0 → w.abv (x i) ≠ 1 →
    ArithmeticJacobian.step (w.comap (algebraMap B N)) ≠ 0 →
    log ((w.comap (algebraMap B N)).abv r) = -ArithmeticJacobian.step (w.comap (algebraMap B N))

/-- There is a marker whose height is at most the field loss plus twice the sum of the test
heights multiplied by the relative degree. -/
public lemma exists_marker [Fintype I] (x : I → N) :
    ∃ r, Marks B r x ∧
      absLogHeight₁ r ≤ fieldLoss B + finrank B N * (∑ i, 2 * absLogHeight₁ (x i)) := by
  classical
  let bad (v : Place B) := ∃ w : Place N, w.comap (algebraMap B N) = v ∧
    ∃ i, x i ≠ 0 ∧ w.abv (x i) ≠ 1
  let m v := if bad v then ArithmeticJacobian.step v else 0
  have hm (v) : m v ≠ 0 → m v = ArithmeticJacobian.step v := by
    by_cases hv : bad v <;> simp [m, hv]
  have hm0 (v) : 0 ≤ m v := by
    dsimp [m]
    split
    · exact ArithmeticJacobian.step_nonneg _
    · exact le_rfl
  have hg0 (w : Place N) : (0 : ℝ) ≤ finrank B N * ∑ i, |log (w.abv (x i))| := by positivity
  have hp : Light m ∧ mean m ≤ finrank B N * (∑ i, 2 * absLogHeight₁ (x i)) := by
    refine pay B hm0 ((hasMean_sum (fun i _ => hasMean_abs_log (x i))).const_mul _) hg0 ?_
    intro v
    dsimp only [m]
    by_cases hv : bad v
    · obtain ⟨w, hw, i, hx, hne⟩ := hv
      refine ⟨w, hw, ?_⟩
      rw [ite_eq_left ⟨w, hw, i, hx, hne⟩]
      apply (weighted_step B hw).trans
      apply mul_le_mul_of_nonneg_left _ w.weight_pos.le
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact ((step_ticks w _).le_abs_log (w.abv.pos hx) hne).trans
        (Finset.single_le_sum (f := fun i => |log (w.abv (x i))|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    · obtain ⟨w, hw⟩ := Place.comap_surjective (algebraMap B N) v
      exact ⟨w, hw, by rw [ite_eq_right hv, mul_zero]; exact mul_nonneg w.weight_pos.le (hg0 w)⟩
  obtain ⟨r, hr, h⟩ := mark hp.1 hm
  refine ⟨r, ?_, hr.trans (add_le_add le_rfl hp.2)⟩
  intro w i hx hne hs
  apply h
  have hv : bad (w.comap (algebraMap B N)) := ⟨w, rfl, i, hx, hne⟩
  rwa [show m _ = _ from ite_eq_left hv]

end AbcDConjecture.Vojta.Unbounded.Transfer
