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
public import AbcDConjecture.Transcendence.Arith.Gauge.Basic
public import AbcDConjecture.Transcendence.Arith.Gauge.NF
import AbcDConjecture.Transcendence.Arith.Gauge.NFLaws
public import AbcDConjecture.Transcendence.Arith.Place.Defs
import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # Weighted sums over places and scalar height
-/

public section

namespace AbcDConjecture.Vojta.Unbounded.Switch

open AbcDConjecture.Transcendence.Arith
open AbcDConjecture.Transcendence.Arith.Gauge

variable {K : Type*} [Field K] [NumberField K]

/-- The mean of the local positive logarithms is the absolute scalar height. -/
lemma hasMean_log_one (x : K) :
    HasMean (fun v : Place K => Real.log (max (v.abv x) 1)) (NumberField.absLogHeight₁ x) := by
  simpa only [map_one, div_one] using ABC.hasMean_height_div x 1

/-- A function vanishing off a finite set has mean given by its weighted sum on that set. -/
lemma hasMean_of_support {S : Finset (Place K)} {f : Place K → ℝ} (h : ∀ v ∉ S, f v = 0) :
    HasMean f (∑ v ∈ S, v.weight * f v) := by
  constructor
  · rw [light_place]
    exact S.finite_toSet.subset fun v hv => of_not_not fun hs => hv (h v hs)
  · rw [mean_place]
    exact finsum_eq_sum_of_support_subset _ fun v hv =>
      of_not_not fun hs => hv (mul_eq_zero_of_right _ (h v hs))

/-- The weighted sum of a nonnegative function over a finite set is at most its mean. -/
lemma sum_le_hasMean {f : Place K → ℝ} {r : ℝ}
    (hf : HasMean f r) (h : ∀ v, 0 ≤ f v) (S : Finset (Place K)) :
    ∑ v ∈ S, v.weight * f v ≤ r := by
  rw [← hf.eq, ← hf.light.hasSum.tsum_eq]
  exact hf.light.hasSum.summable.sum_le_tsum S (fun v _ => mul_nonneg v.weight_pos.le (h v))

end AbcDConjecture.Vojta.Unbounded.Switch
