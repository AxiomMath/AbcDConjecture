/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
/-
Assembled by AxiomProver.
-/
/- Ported with adaptations from ProjectVD, VD/MathlibSubmitted/ChordLength.lean,
   commit 5606b50ee6348c502410a0526be26e0dac7a1bc2. -/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# Chord lengths on complex circles

This file establishes a lower bound for the distance from a point on a circle to an arbitrary
point.
-/

public section

namespace AbcDConjecture.Green.LLD

open Complex ComplexConjugate

/--
Law of cosines for the chord from a point of the circle `circleMap 0 r` to an arbitrary point `a`.
See `norm_circleMap_zero_sub_sq'` for the half-angle form.
-/
private theorem norm_circleMap_zero_sub_sq (r θ : ℝ) (a : ℂ) :
    ‖circleMap 0 r θ - a‖ ^ 2 = r ^ 2 + ‖a‖ ^ 2 - 2 * r * ‖a‖ * Real.cos (θ - a.arg) := by
  rw [← ofReal_inj, ← normSq_eq_norm_sq, normSq_sub]
  suffices (circleMap 0 r θ * conj a).re = r * ‖a‖ * Real.cos (θ - a.arg) by
    simp [normSq_eq_norm_sq, -mul_re, this, mul_assoc]
  conv_lhs => rw [← norm_mul_exp_arg_mul_I a, ← circleMap_zero, conj_circleMap_zero,
    circleMap_zero_mul, circleMap_zero_re, ← sub_eq_add_neg]

/--
Law of cosines for the chord from a point of the circle `circleMap 0 r` to an arbitrary point `a`,
half-angle form. For `r = 1` and `a = 1`, see also `Complex.norm_exp_I_mul_ofReal_sub_one`.
-/
private theorem norm_circleMap_zero_sub_sq' (r θ : ℝ) (a : ℂ) :
    ‖circleMap 0 r θ - a‖ ^ 2
      = (r - ‖a‖) ^ 2 + 4 * r * ‖a‖ * Real.sin ((θ - a.arg) / 2) ^ 2 := by
  have h := Real.sin_sq_eq_half_sub ((θ - a.arg) / 2)
  rw [show 2 * ((θ - a.arg) / 2) = θ - a.arg by ring] at h
  rw [norm_circleMap_zero_sub_sq]
  linear_combination (-(4 * r * ‖a‖)) * h

/--
Points of the circle `circleMap 0 r` keep distance at least `r * |sin ((θ - arg a) / 2)|` from any
point `a`. The bound is sharp: equality holds for `a = 0` and `θ = π`.
-/
theorem mul_abs_sin_le_norm_circleMap_zero_sub {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (a : ℂ) :
    r * |Real.sin ((θ - a.arg) / 2)| ≤ ‖circleMap 0 r θ - a‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [mul_pow, sq_abs, norm_circleMap_zero_sub_sq']
  nlinarith [mul_nonneg (sub_nonneg.2 (Real.sin_sq_le_one ((θ - a.arg) / 2)))
      (sq_nonneg (r - ‖a‖)),
    mul_nonneg (mul_nonneg (sq_nonneg (Real.sin ((θ - a.arg) / 2))) (norm_nonneg a))
      (by positivity : (0 : ℝ) ≤ 2 * r + ‖a‖)]

end AbcDConjecture.Green.LLD
