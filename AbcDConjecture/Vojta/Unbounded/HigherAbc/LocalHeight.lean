/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.HigherAbc.HyperplaneJacobian
public import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.Basic
import AbcDConjecture.ABC.HeightBounds
import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
import AbcDConjecture.Transcendence.Arith.Gauge.Basic
import AbcDConjecture.Transcendence.Arith.Gauge.NF
import AbcDConjecture.Transcendence.Arith.Gauge.NFLaws
import AbcDConjecture.Transcendence.Arith.Place.Budget
import AbcDConjecture.Transcendence.Arith.Place.Defs
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.LocalPenalty
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Ramification
import AbcDConjecture.Vojta.Unbounded.HigherAbc.CoordinateIndices
import AbcDConjecture.Vojta.Unbounded.LocalRadical
import AbcDConjecture.Vojta.Unbounded.RadicalExtension
import AbcDConjecture.Vojta.Unbounded.RadicalProperties
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Comparing the height with a hyperplane Jacobian score

At each place, omit a tail coordinate of largest absolute value. The omitted coordinate controls
the local maximum of the original tuple, up to an archimedean error from the sum relation. The
product formula cancels the contribution of the common denominator in the Jacobian, and the
projective radical covers all the chart penalties.
-/

public section

namespace AbcDConjecture.Vojta.Unbounded.HigherAbc

open AbcDConjecture.Transcendence.Arith AbcDConjecture.Transcendence.Arith.Gauge
open AbcDConjecture.Vojta.Geometry.ArithmeticJacobian Real

variable {m : ℕ} {E : Type} [Field E] [NumberField E]
  {a : Fin (m + 2) → E} (v : Place E)

private lemma max_tail (hsum : ∑ j, a j = 0) (hne : ∀ j, a j ≠ 0)
    (k : Fin (m + 1)) (hk : ∀ j : Fin (m + 1), v.abv (a j.succ) ≤ v.abv (a k.succ)) :
    log (v.abvMax a) - arch v (log (m + 1)) ≤ log (v.abv (a k.succ)) := by
  have ha : 0 < v.abvMax a := v.abvMax_pos (Set.finite_range _) (by
    intro h
    exact hne 0 (congrFun h 0))
  have h := v.abv.pos (hne k.succ)
  rw [sub_le_iff_le_add', log_le_iff_le_exp ha, exp_add, exp_log h]
  apply v.abvMax_le (mul_nonneg (exp_pos _).le h.le)
  intro j
  induction j using Fin.cases with
  | zero =>
    rw [Fin.sum_univ_succ] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum, AbsoluteValue.map_neg]
    have hs := (isSeminorm_abv v).sum_bound' (f := fun j : Fin (m + 1) => a j.succ) h.le hk
    rw [Fintype.card_fin, Nat.cast_add_one] at hs
    exact hs
  | succ j =>
    refine (hk j).trans (le_mul_of_one_le_left h.le (one_le_exp (arch_nonneg v (log_nonneg ?_))))
    exact le_add_of_nonneg_left (Nat.cast_nonneg m)

private lemma log_tailJac {x : Fin (m + 1) → E} (hne : ∀ j, x j ≠ 0) (k : Fin (m + 1)) :
    log (v.abv (tailJac x k)) = log (v.abv (x k)) - log (v.abv (∏ j, x j)) := by
  have hs : v.abv (if k = Fin.last m then 1 else -1) = 1 := by split <;> simp
  have hp : ∏ j, x j ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hne j)
  rw [tailJac, map_mul, hs, mul_one, map_div₀, log_div
    (v.abv.pos (hne k)).ne' (v.abv.pos hp).ne']

private lemma penalty_tail (h1 : a 0 = 1) (k : Fin (m + 1)) :
    penalty v ((a ∘ Fin.succ) ∘ skip k) ≤ localRad a v := by
  by_cases h : ∀ i j, v.abv (a i) = v.abv (a j)
  · rw [localRad_eq_zero h, penalty_of_unit]
    intro j
    simp only [Function.comp_apply]
    rw [h _ 0, h1, map_one]
  · rw [localRad_eq_step h]
    exact penalty_le ..

private lemma hasMean_score {x : Fin (m + 1) → E} (hne : ∀ j, x j ≠ 0)
    (sel : Place E → Fin (m + 1)) :
    HasMean (fun v => log (v.abv (tailJac x (sel v))) - penalty v (x ∘ skip (sel v)))
      (score x sel) :=
  ⟨(finiteSupport_log _ _).sub (finiteSupport_penalty
      (f := fun k => x ∘ skip k) (fun _ _ => hne _) _), rfl⟩

/-- For a zero-sum tuple with nonzero coordinates and first coordinate `1`, some chart selection
has score at least the normalized projective height minus the radical and `log (m + 1)`. -/
lemma height_score (hsum : ∑ j, a j = 0) (hne : ∀ j, a j ≠ 0) (h1 : a 0 = 1) :
    ∃ sel, tupleHeight a - log (m + 1) - radical a ≤ score (a ∘ Fin.succ) sel := by
  let x := a ∘ Fin.succ
  have hx j : x j ≠ 0 := hne _
  choose sel hsel using fun (v : Place E) => v.exists_eq_abvMax (Set.finite_range x)
  refine ⟨sel, ?_⟩
  rw [tupleHeight_eq, ← sub_zero (projectiveHeight a - _)]
  refine ((((ABC.hasMean_projectiveHeight (Set.finite_range _)).sub (hasMean_arch _)).sub
      (hasMean_log (∏ j, x j))).sub (hasMean_localRad hne)).le (hasMean_score hx sel) ?_
  intro v
  rw [log_tailJac v hx]
  exact sub_le_sub
    (sub_le_sub (max_tail v hsum hne _ (fun j =>
      (v.le_abvMax (Set.finite_range x) j).trans_eq (hsel v).symm)) le_rfl)
    (penalty_tail v h1 _)

end AbcDConjecture.Vojta.Unbounded.HigherAbc
