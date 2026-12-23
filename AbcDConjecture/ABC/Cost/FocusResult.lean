/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Cost.FocusSpec
import AbcDConjecture.ABC.Cost.FocusDefs
import AbcDConjecture.ABC.Cost.FocusLower
import AbcDConjecture.ABC.Cost.FocusPlay
import AbcDConjecture.ABC.Cost.MarkedTensor
import AbcDConjecture.ABC.Cost.UpperBasic
import AbcDConjecture.ABC.Cost.UpperDefs
import AbcDConjecture.ExtendedRiemannHypothesis.Price.Defs
import AbcDConjecture.Transcendence.Tensor.Flat.Defs
import AbcDConjecture.Transcendence.Tensor.Layout
import AbcDConjecture.Transcendence.Tensor.Price
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF

/-!
# Activation inequality

The cold lower bound uses the partial direct sum bonus for the matching tensor.
The residue upper bound prices the actual test output and its corrections. Grouping
errors by position and by whether the test hit the distinguished factor gives
`2 * m` groups rather than `m ^ 2`.
-/

namespace AbcDConjecture.ABC.Cost

open AbcDConjecture.Transcendence.Tensor AbcDConjecture.ExtendedRiemannHypothesis NumberField

namespace Focus

variable {k : Type} [Field k]
variable {R : UpperPrice k} {n : ℕ} {s : Finset Plane} {A M T : Plane} {u fee err : ℝ}

/-- The total error of the test is bounded using one old-factor contribution,
one single-test error cost, and the cost of summing `2 * (n + 1)` groups. -/
private theorem error [NeZero n]
    {X B : Type} [Finite X] [Finite B]
    {L : Layout Plane X} {U C : X → k}
    {test : (X → k) → X × B × B → k}
    (hs : s.Nonempty) (hsupp : (scene L M A T n B).supp ⊆ s)
    (hu : R.Cheap L U u) (hf : 0 ≤ fee)
    (hn : R.Cheap (wave L M n) (markedTensor n U C) (n * u + fee))
    (ha : R.Cheap (L.prod (Layout.wire A T B)) (test U) err)
    (hb : R.Cheap (L.prod (Layout.wire A T B))
      (test C - tmul C (wire B k)) err) :
    R.Cheap (scene L M A T n B)
      (actual U C test - tmul (focus (n + 1) U C) (wire B k))
      ((n * u + fee) + (err + Flat.width s * (Real.log (n + 1) + Real.log 2))) := by
  have terms (p : Fin (n + 1) × Bool) :
      R.Cheap (scene L M A T n B) (flaw U C test p) ((n * u + fee) + err) := by
    rw [add_comm _ err]
    rcases p with ⟨j, _ | _⟩
    · exact (ha.tmul hn).res (res_miss ..)
    · have power := (hu.tpow n).mono (le_add_of_nonneg_right hf)
      exact (hb.tmul power).res (res_hit ..)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have allTerms := R.sum hs hsupp terms
  rw [sum_flaw, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Real.log_mul hpos.ne' two_ne_zero] at allTerms
  simpa only [add_assoc] using allTerms

/-- Upper price for the matching tensor with its wire. -/
private theorem upper [NeZero n]
    {X H B V : Type} [Finite X] [Fintype H] [Finite B] [Fintype V]
    {L : Layout Plane (X × H)} {U C : X × H → k}
    (hs : s.Nonempty) (hsupp : (scene L M A T n B).supp ⊆ s)
    (shape : ∃ D : Layout Plane X, L = D.prod (Layout.atom T H))
    (hu : R.Cheap L U u) (hfee : 0 ≤ fee)
    (hn : R.Cheap (wave L M n) (markedTensor n U C) (n * u + fee))
    (hn' : R.Cheap (wave L M (n + 1)) (markedTensor (n + 1) U C) (((n + 1 : ℕ) : ℝ) * u + fee))
    (htest : HasTest R A T B V L U C err) :
    R.Cheap (scene L M A T n B)
      (tmul (focus (n + 1) U C) (wire B k))
      ((n * u + fee) + max
        (u + dist A T * Real.log (n + 1) + dist A T * Real.log (Nat.card V))
        (err + Flat.width s * (Real.log (n + 1) + Real.log 2)) +
        Flat.width s * Real.log 2) := by
  obtain ⟨f, g, hf, hg, huErr, hcErr⟩ := htest
  have tags := R.wire A T (Fin (n + 1))
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at tags
  have hactual := ((hn'.tmul tags).tmul (R.wire A T V)).res
    (res_actual f g shape hf hg U C)
  have reorg (x y : ℝ) :
      ((n + 1 : ℕ) : ℝ) * u + fee + x + y = (n * u + fee) + (u + x + y) := by
    rw [Nat.cast_add_one]
    ring
  rw [reorg] at hactual
  have herror := error hs hsupp hu hfee hn huErr hcErr
  have both := hactual.sub herror hs hsupp
  rwa [sub_sub_cancel, ← add_max] at both

end Focus

/-- Generic activation bound for the distinguished-position test. -/
public theorem activation : Activation := by
  intro K k _ _ _ X H B V _ _ _ _ _ A M T s m L U C P R red u c fee err w d
    hm hA hM hT hbonus hshape hL hU hC hfee hMarked hRec hw hd htest
  obtain (_ | n) := m
  · omega
  have : NeZero n := ⟨by omega⟩
  have hs : s.Nonempty := ⟨_, hA⟩
  have hfocus := focal_supp (n + 1) hL hM hA hT
  have hsupp : (Focus.scene L M A T n B).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset hfocus (FocusIdx.wire_supp hA hT))
  have coupons (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n + 1) :
      R.Cheap (wave L M i) (markedTensor i (red ∘ U) (red ∘ C)) (i * u + fee) := by
    rw [← markedTensor_map]
    apply hRec.reduce
    rw [markedTensor_map]
    exact hMarked i hi hi'
  have upper := Focus.upper hs hsupp hshape (hRec.reduce hU.le) hfee
    (coupons n (by omega) (by omega))
    (coupons (n + 1) (by omega) le_rfl) htest
  rw [← focus_map] at upper
  have back := hRec.recover upper hs hfocus hA hT hw hd
  rw [focus_map] at back
  have lower := focus_lower P.toPrice hbonus n hfocus hU hC
  have both := (add_le_add lower le_rfl).trans back
  rw [← WithBot.coe_add, WithBot.coe_le_coe] at both
  rw [Nat.cast_add, Nat.cast_one]
  linear_combination both

end AbcDConjecture.ABC.Cost
