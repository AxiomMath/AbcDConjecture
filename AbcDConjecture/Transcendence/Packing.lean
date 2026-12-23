/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Packing in a finite-dimensional real normed space

A separated finite family in a ball has bounded cardinality, by comparing the
Haar measures of the disjoint open balls of half the separation radius.
-/

@[expose] public section
namespace AbcDConjecture.Transcendence.Packing

open MeasureTheory MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {α : Type*} {r R : ℝ}

/-- A finite packing in a closed ball. -/
theorem card_le (hr : 0 < r) (hR : 0 ≤ R) (s : Finset α) (f : α → E) (c : E)
    (hb : ∀ x ∈ s, dist (f x) c ≤ R)
    (hs : (s : Set α).Pairwise fun x y => r ≤ dist (f x) (f y)) :
    (s.card : ℝ) ≤ (1 + 2 * R / r) ^ Module.finrank ℝ E := by
  borelize E
  let μ : Measure E := addHaar
  have : ProperSpace E := FiniteDimensional.proper_real E
  have vol (x : E) (t : ℝ) (ht : 0 < t) :
      μ.real (Metric.ball x t) = t ^ Module.finrank ℝ E * μ.real (Metric.ball 0 1) := by
    simp [Measure.real, μ.addHaar_ball_of_pos x ht, ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
  have sub : ⋃ x ∈ s, Metric.ball (f x) (r / 2) ⊆ Metric.ball c (r / 2 + R) :=
    Set.iUnion₂_subset fun x hx y hy =>
      (dist_triangle y (f x) c).trans_lt (add_lt_add_of_lt_of_le hy (hb x hx))
  have h := measureReal_mono (μ := μ) sub
  have disj : (s : Set α).PairwiseDisjoint (fun x => Metric.ball (f x) (r / 2)) :=
    fun _ hx _ hy hn => Metric.ball_disjoint_ball (by rw [add_halves]; exact hs hx hy hn)
  rw [measureReal_biUnion_finset disj (fun _ _ => measurableSet_ball),
    vol _ _ (by positivity)] at h
  simp_rw [fun x => vol x (r/2) (by positivity)] at h
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h
  have hv : 0 < μ.real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ _ zero_lt_one).ne' (by finiteness)
  rw [show r / 2 + R = (1 + 2 * R / r) * (r / 2) by field_simp, mul_pow] at h
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right h hv) (by positivity)

end AbcDConjecture.Transcendence.Packing
