/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Polar.Signs
public import AbcDConjecture.ABC.Polar.Statement
import AbcDConjecture.ABC.Polar.DualTransfer
import AbcDConjecture.ABC.Polar.Linear
import AbcDConjecture.ABC.Polar.RetractionTriangular
import AbcDConjecture.ABC.Witt.Defs
import AbcDConjecture.ABC.Witt.Weight
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Tactic.NormNum.Basic

/-!
# Equivariant polarization

A linear retraction for the encoding matrix lifts to a triangular retraction on
Witt distributions in bounded weight. Its transpose preserves the unit and
jet congruences and has a separate weighted degree bound in each channel.
-/

namespace AbcDConjecture.ABC.Polar

open AbcDConjecture.ABC.Witt Filter Fintype

/-- Equivariant polarization (§5), in jet-compatible form. -/
public theorem polar : PolarStatement := by
  intro I J _ _ _ _ A s q hA hs hq
  classical
  filter_upwards [lineRetraction hA hq, eventually_gt_atTop (card I * q)] with p hp hb
  intro hp'
  let : NeZero s := ⟨hs.ne'⟩
  obtain ⟨⟨b, hb'⟩, ⟨r⟩⟩ := hp
  let D := card I * q * p ^ (s - 1) / 10000
  have hpow : 0 < p ^ (s - 1) := pow_pos hp'.out.pos _
  have hdiv : D / p ^ (s - 1) ≤ card I * q / 10000 := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_div_mul_right _ _ hpow]
  obtain ⟨r'⟩ := triRetraction_theorem hb' (image_isWeightedHomogeneous A)
    (image_coeff p A) r hdiv
  have hD : (D : ℝ) < (p : ℝ) ^ s := by
    have h : D < p ^ s :=
      calc
        D ≤ card I * q * p ^ (s - 1) := Nat.div_le_self _ _
        _ < p * p ^ (s - 1) := Nat.mul_lt_mul_of_pos_right hb hpow
        _ = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs]
    exact_mod_cast h
  have hdeg (f : WP J s (ZMod p))
      (h : Deg (wt p) ((card I : ℝ) * q * (p : ℝ) ^ (s - 1) / 10000) f) :
      Deg (wt p) D f := by
    intro m hm
    have hmul := (le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp (h m hm)
    rw [weight_wt] at hmul ⊢
    rw [Nat.cast_le, Nat.le_div_iff_mul_le (by decide : 0 < 10000)]
    exact_mod_cast hmul
  exact ⟨{
    T := transfer r' hD
    one := transfer_one r' hD
    deg := transfer_axis r' hD
    jet := fun hf hg h => jet_transfer r' hD (hdeg _ hf) (hdeg _ hg) h
  }⟩

end AbcDConjecture.ABC.Polar
