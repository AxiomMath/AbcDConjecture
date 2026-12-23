/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.Degree
public import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.SharedFactors
import AbcDConjecture.ABC.Witt.Vec
import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.Concentration
import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.ExceptionalPolynomial
import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.InitialPolynomial
import Mathlib.Computability.Partrec
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr.Core
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.RingNF

/-! # The effective Witt polynomial bound

The explicit scale meets the regularity margin for the simultaneous tests.
The resulting initial target gives the exceptional polynomial by Witt elimination.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount

open AbcDConjecture.ABC.Witt Filter

lemma unit_ge {n : ℕ} (hn : 0 < n) (E m : ℕ) :
    10 * E ≤ unitScale n E m := by
  unfold unitScale buffer
  exact ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_left _ hn)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

lemma margin {n E A s P : ℝ} (hn : 1 ≤ n) (he : 0 < E)
    (ha : 0 < A) (hp : 0 < P) (hw : 2 * (E + s) ≤ A) :
    let T := n * (10 * E + 2) * A
    Margin n s E (2 * (1 / T)) (T * P) (10 * E * (A * P)) (A * P) := by
  intro T t ht
  have : 0 < n := zero_lt_one.trans_le hn
  have h : 3 ≤ n * (10 * E + 2) / E :=
    (le_div_iff₀ he).mpr (le_trans (by linarith : 3 * E ≤ 10 * E + 2)
      (le_mul_of_one_le_left (by positivity) hn))
  calc
    _ = (t - 1) * (10 * E + 2) * A * P - (n * (10 * E + 2) / E) * t * A * P +
        2 * (E + s) * P := by
      dsimp only [T]; field_simp
    _ ≤ (t - 1) * (10 * E + 2) * A * P - 3 * t * A * P + A * P := by gcongr
    _ = _ := by ring

lemma start {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β]
    {E m p : ℕ} [Fact p.Prime] (he : 0 < E) (hp : E < p)
    (hm : m = number (Fintype.card α) (Fintype.card β) E)
    (M : β → (Matrix α α (W p (m + 1) (ZMod p)))ˣ) :
    let T := unitScale (Fintype.card α) E m
    ∃ f, f ≠ 0 ∧ IsTarget E M (2 * (1 / T)) (T * (p : ℝ) ^ m) f := by
  have : 0 < p := he.trans hp
  have : 0 < buffer E m := by unfold buffer; positivity
  dsimp only
  refine initial (k := 10 * E) (L := dilation (Fintype.card α) E)
    (B := buffer E m * p ^ m) M hp (by positivity) hm (by positivity) ?_ ?_ ?_ ?_
  · exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · unfold unitScale
    push_cast
    exact (mul_assoc ..).ge
  · unfold dilation unitScale
    push_cast
    conv_rhs => rw [add_mul, one_mul]
    refine lt_of_eq_of_lt ?_ (lt_add_of_pos_right _ (by positivity))
    ring
  · unfold unitScale
    push_cast
    apply margin (by exact_mod_cast (Fintype.card_pos (α := α))) (by positivity)
      (by positivity) (by positivity)
    unfold buffer
    push_cast
    exact le_add_of_nonneg_right (by positivity)

/-- The explicit exceptional degree guarantees the Witt polynomial bound. -/
public theorem wittPolynomialBound : WittPolynomialBound exceptionalDegree := by
  intro α β _ _ _ _
  let n := Fintype.card α
  let b := Fintype.card β
  have hn : 0 < n := Fintype.card_pos
  refine ⟨(primrec_exceptionalDegree (.const n) (.const b) .id).to_comp, fun E he => ?_⟩
  have he' : 0 < E := (Nat.mul_pos (by decide) hn).trans_le he
  let m := number n b E
  let T := unitScale n E m
  have hm : 10 ^ 6 ≤ m := slots_ge _ _ _
  have hu := unit_ge hn E m
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hu
  refine ⟨m + 1, T, 1 / T, Nat.le_succ_of_le hm, hT, by positivity,
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu), ?_⟩
  intro _
  filter_upwards [eventually_gt_atTop E, eventually_gt_atTop (exceptionalDegree n b E)]
    with p hp hp'
  intro _ M
  obtain ⟨f, hne, hf⟩ := start he' hp rfl M
  unfold exceptionalDegree at hp' ⊢
  exact IsTarget.project hT hp' hne hf

end AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount
