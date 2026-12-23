/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

import AbcDConjecture.Transcendence.Arith.AlgHeight.Basic
public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
public import AbcDConjecture.Transcendence.Arith.Gauge.Basic
public import AbcDConjecture.Transcendence.Arith.Gauge.NF
public import AbcDConjecture.Transcendence.Arith.Place.Budget
public import AbcDConjecture.Transcendence.Arith.Place.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Range
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Height.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Defs

/-! # Local absolute values and the absolute logarithmic height -/

public section

namespace AbcDConjecture.ABC

open Real AbcDConjecture.Transcendence.Arith
open AbcDConjecture.Transcendence.Arith.Gauge
open scoped IntermediateField

variable {K ι : Type*} [Field K] [NumberField K]

private lemma abvMax_pair (v : Place K) (x : Fin 2 → K) :
    v.abvMax x = max (v.abv (x 0)) (v.abv (x 1)) := by
  refine le_antisymm (v.abvMax_le ((v.abv.nonneg _).trans (le_max_left _ _)) ?_) ?_
  · intro i
    rcases eq_or_ne i 0 with rfl | hi
    · exact le_max_left _ _
    · rw [Fin.eq_one_of_ne_zero i hi]
      exact le_max_right _ _
  · exact max_le (v.le_abvMax (Set.finite_range x) 0) (v.le_abvMax (Set.finite_range x) 1)

/-- The mean of the local log maxima is the absolute projective height. -/
lemma hasMean_projectiveHeight {x : ι → K} (hx : (Set.range x).Finite) :
    HasMean (fun v : Place K => log (v.abvMax x)) (projectiveHeight x) := by
  rw [projectiveHeight_eq hx, Place.logHeight_eq _ hx]
  exact ⟨Place.hasFiniteSupport_log_abvMax hx, rfl⟩

/-- The projective height of a pair agrees with the height of the quotient. -/
lemma projectiveHeight_pair (a b : K) :
    projectiveHeight ![a, b] = NumberField.absLogHeight₁ (a / b) := by
  let x := a / b
  let F := ℚ⟮x⟯
  let y : F := IntermediateField.AdjoinSimple.gen ℚ x
  have : NumberField F := NumberField.of_intermediateField F
  have hmap : algebraMap F K ∘ ![y, 1] = ![x, 1] := by
    apply funext
    exact Fin.forall_fin_two.mpr ⟨rfl, map_one _⟩
  rw [projectiveHeight_eq (Set.finite_range _), ← Height.logHeight₁_div_eq_logHeight]
  change Height.logHeight₁ x / Module.finrank ℚ K = NumberField.absLogHeight₁ x
  rw [NumberField.absLogHeight₁, NumberField.absMulHeight₁,
    dite_eq_left (Algebra.IsIntegral.isIntegral (R := ℚ) x), log_rpow (Height.mulHeight₁_pos y),
    ← Height.logHeight₁_eq_log_mulHeight₁, mul_comm _ (Height.logHeight₁ y), ← div_eq_mul_inv,
    Height.logHeight₁_eq_logHeight, Height.logHeight₁_eq_logHeight, ← hmap]
  exact Place.normalized_logHeight_comp (algebraMap F K) (Set.finite_range ![y, 1])

/-- The mean of the local log maxima of `a` and `b` is the height of `a / b`. -/
lemma hasMean_height_div (a b : K) :
    HasMean (fun v : Place K => log (max (v.abv a) (v.abv b)))
      (NumberField.absLogHeight₁ (a / b)) := by
  have h := hasMean_projectiveHeight (Set.finite_range ![a, b])
  simp only [abvMax_pair, projectiveHeight_pair] at h
  exact h

/-- The absolute value at any place is bounded by the exponential of the relative height. -/
lemma abv_le_height (v : Place K) (x : K) :
    v.abv x ≤ exp (Module.finrank ℚ K * NumberField.absLogHeight₁ x) := by
  have hf := Set.finite_range ![x, (1 : K)]
  have hpos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hheight : NumberField.absLogHeight₁ x = projectiveHeight ![x, 1] := by
    simpa only [div_one] using (projectiveHeight_pair x 1).symm
  rw [hheight, projectiveHeight_eq hf, mul_div_cancel₀ _ hpos.ne']
  exact (v.le_abvMax hf 0).trans (v.abvMax_le_exp_logHeight hf fun w => by
    rw [abvMax_pair]
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, map_one] using
      (le_max_right (w.abv x) 1))

end AbcDConjecture.ABC
