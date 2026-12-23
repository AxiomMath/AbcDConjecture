/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.HeightPrice.Offers
public import AbcDConjecture.ABC.HeightPrice.Patched
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Defs
public import AbcDConjecture.Transcendence.Arith.Gauge.Defs
public import AbcDConjecture.Transcendence.Arith.Gauge.NF
public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import AbcDConjecture.Transcendence.Tensor.Flat.Defs
public import AbcDConjecture.Transcendence.Tensor.Layout
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import AbcDConjecture.ExtendedRiemannHypothesis.Price.Arch
import AbcDConjecture.ExtendedRiemannHypothesis.Price.ArchMagnitude
import AbcDConjecture.ExtendedRiemannHypothesis.Price.Height.Arithmetic
import AbcDConjecture.ExtendedRiemannHypothesis.Price.Sum
import AbcDConjecture.Transcendence.Arith.Place.Approx
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Gluing local price corrections

Combine the local approximants into one correction at the finite places and
one at the infinite places, with a uniform price overhead.
-/

namespace AbcDConjecture.ABC.HeightPrice

open Real NumberField
open AbcDConjecture.Transcendence Tensor Arith Gauge
open AbcDConjecture.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

private theorem approx_inf (z : InfinitePlace K → K) {ε : InfinitePlace K → ℝ}
    (hε : ∀ w, 0 < ε w) : ∃ c : K, ∀ w, w (c - z w) ≤ ε w := by
  have hi : Function.Injective (.inf : InfinitePlace K → Place K) := @Place.inf.inj K _
  obtain ⟨c, hc⟩ := Place.weak_approx hi Set.finite_univ (fun w => algebraMap K _ (z w))
    (fun w _ => hε w)
  refine ⟨c, fun w => ?_⟩
  have h := (hc w trivial).le
  rw [← map_sub, Place.norm_algebraMap, Place.abv_inf] at h
  exact h

variable [Finite X] {T : X → K}

private theorem glue_inf {r : InfinitePlace K → ℝ} {Y : InfinitePlace K → X → K}
    (h : ∀ w, Bound (.inf w) (T - Y w) (r w)) :
    ∃ d : InfinitePlace K → K, ∀ w, Bound (.inf w) (T - ∑ i, d i • Y i) (r w + 1) := by
  classical
  let S w := ∑ i, archEu w (Y i)
  have hS w : 0 ≤ S w := Finset.sum_nonneg (fun _ _ => archEu_nonneg ..)
  let ε w := exp (r w) / (S w + 1)
  have hε w : 0 < ε w := div_pos (exp_pos _) (by linarith only [hS w])
  let δ (i w : InfinitePlace K) : K := if w = i then 1 else 0
  choose d hd using fun i => approx_inf (δ i) hε
  refine ⟨d, fun w => ?_⟩
  have herr : Bound (.inf w) (∑ i, (d i - δ i w) • Y i) (r w) := calc
    _ ≤ _ := archEu_sum_le w ..
    _ ≤ ε w * S w := by
      simp only [S, Finset.mul_sum, archEu_smul]
      exact Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (hd i w) (archEu_nonneg ..))
    _ ≤ ε w * (S w + 1) := by nlinarith only [hε w]
    _ = exp (r w) := div_mul_cancel₀ _ (by linarith only [hS w])
  have hh : (∑ i, δ i w • Y i) = Y w := by simp [δ, ite_smul]
  simp only [sub_smul, Finset.sum_sub_distrib, hh] at herr
  simpa [ga_inf] using (h w).add herr.neg

variable {s : Finset Plane} {H : ColdPrice K} {L : Layout Plane X}

omit [NumberField K] in
private theorem combination (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {ι : Type} [Fintype ι] {h g c : ℝ} {Y : ι → X → K}
    (hc : Flat.width s * log (Fintype.card ι) ≤ c)
    (hy : ∀ i, H.val L (Y i) ≤ ↑(h - g)) (d : ι → K) :
    H.val L (∑ i, d i • Y i) ≤ ↑(h - (g - c)) := by
  refine (H.val_sum_le hs hL (fun i => (fee_smul_le ..).trans (hy i))).trans ?_
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  linarith only [hc]

/-- Maximum of the price costs of summing over the selected finite places `S`
and over all infinite places. -/
public noncomputable def overhead (s : Finset Plane) (S : Finset (FinPlace K)) : ℝ :=
  max (Flat.width s * log (Fintype.card S))
      (Flat.width s * log (Fintype.card (InfinitePlace K)))

/-- Patch for an integral tensor, losing a price `overhead` depending only
on the sites and the sets of places, and one nat at infinity. -/
public theorem patch (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (S : Finset (FinPlace K)) (hi : ∀ x, IsIntegral ℤ (T x))
    {h g : ℝ} (hp : H.val L T = ↑h)
    {a : Place K → ℝ} (ha : ∀ v ∉ S, a (.fin v) = 0)
    (hz : ∀ v, ∃ Y, H.val L Y ≤ ↑(h - g) ∧ Bound v (T - Y) (a v)) :
    ∃ F A, Patched H L T h (g - overhead s S) (fun v => a v + Gauge.arch v 1) F A := by
  choose Y hy hy' using hz
  obtain ⟨d, hd⟩ := glue (r := fun v => a (.fin v)) ha hi
    (Z := fun i : S => Y (.fin i.val)) (fun i => hy' (.fin i.val))
  obtain ⟨e, he⟩ := glue_inf (Y := fun w => Y (.inf w)) (fun w => hy' (.inf w))
  refine ⟨_, _, ⟨hp,
    combination hs hL (le_max_left ..) (fun i : S => hy (.fin i.val)) d,
    combination hs hL (le_max_right ..) (fun w => hy (.inf w)) e,
    fun v => ?_, fun w => ?_⟩⟩
  · rw [ga_fin, add_zero]
    exact hd v
  · rw [ga_inf]
    exact he w

end AbcDConjecture.ABC.HeightPrice
