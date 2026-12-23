/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

import AbcDConjecture.ABC.HeightBounds
public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
public import AbcDConjecture.Transcendence.Arith.Gauge.Basic
public import AbcDConjecture.Transcendence.Arith.Gauge.NF
import AbcDConjecture.Transcendence.Arith.Gauge.NFLaws
public import AbcDConjecture.Transcendence.Arith.Place.Budget
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Local terms in the linear forms estimate

The absolute value at a place extends the usual absolute value at the place below it in `ℚ`.
The corresponding global sum uses local-degree weights.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms

open AbcDConjecture.Transcendence.Arith AbcDConjecture.Transcendence.Arith.Gauge
open Fintype (card)

variable {K γ : Type*} [Field K] [NumberField K]

/-- The logarithmic local loss from selecting coordinate `i` instead of the largest coordinate. -/
def lam (a : γ → K) (v : Place K) (i : γ) : ℝ :=
  Real.log (v.abvMax a) - Real.log (v.abv (a i))

lemma lam_nonneg [Finite γ] {a : γ → K} (ha : ∀ i, a i ≠ 0) (v : Place K) (i : γ) :
    0 ≤ lam a v i :=
  sub_nonneg.mpr <| Real.log_le_log (v.abv.pos (ha i)) (v.le_abvMax (Set.finite_range a) i)

variable {α : Type*}

/-- Averaging the loss at a fixed coordinate recovers the projective height. -/
lemma hasMean_lam [Finite γ] (a : γ → K) (i : γ) :
    HasMean (fun v => lam a v i) (projectiveHeight a) := by
  simpa only [sub_zero, lam, abv_place] using
    (ABC.hasMean_projectiveHeight (Set.finite_range a)).sub (hasMean_log (a i))

/-- Selecting a coordinate separately at each place preserves finite support. -/
lemma light_lam [Finite γ] (a : γ → K) (sel : Place K → γ) :
    Light (fun v => lam a v (sel v)) :=
  light_iff_eventually.mpr <|
    (Filter.eventually_all.mpr fun i => (hasMean_lam a i).light.eventually).mono
      fun v h => h (sel v)

/-- A finite sum of selected-coordinate losses has finite support. -/
lemma light_sum_lam [Finite γ] [Fintype α] (a : γ → K) (sel : Place K → α → γ) :
    Light (fun v => ∑ i, lam a v (sel v i)) :=
  light_sum (f := fun i v => lam a v (sel v i)) fun i _ => light_lam a (fun v => sel v i)

/-- Each coordinate contributes the same projective height to the mean of their sum. -/
lemma hasMean_sum_lam [Fintype γ] (a : γ → K) :
    HasMean (fun v => ∑ i, lam a v i) (card γ * projectiveHeight a) := by
  simpa using hasMean_sum (s := Finset.univ) (fun i _ => hasMean_lam a i)

/-- Bound a sum of selected-coordinate losses by repeatedly charging the full tuple. -/
lemma mean_sum_lam_le [Fintype γ] [Fintype α] {a : γ → K} (ha : ∀ i, a i ≠ 0)
    (sel : Place K → α → γ) :
    mean (fun v => ∑ i, lam a v (sel v i)) ≤ card α * card γ * projectiveHeight a := by
  rw [mul_assoc]
  apply (light_sum_lam a sel).hasMean.le ((hasMean_sum_lam a).const_mul _)
  intro v
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun _ _ => Finset.single_le_sum
    (f := lam a v) (fun i _ => lam_nonneg ha v i) (Finset.mem_univ _)

end AbcDConjecture.Vojta.Unbounded.LinearForms
