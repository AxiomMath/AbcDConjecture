/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.CancellationLine
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
import AbcDConjecture.Geometry.FourTermPlane
import Mathlib.Tactic.Linarith.Frontend

/-! # Numerical slopes of rational curves in the four-term plane -/

public section

namespace AbcDConjecture.Examples

open Vojta.Unbounded.Four

/-- The slope bound used in Remark 6.1. A rational curve has exactly two marks precisely
on a cancellation line. Away from these lines its denominator `r - 2` is positive and its
slope is at most three. -/
theorem rational_plane_slope (s : Curve) (hg : s.g = 0) :
    (s.r = 2 ↔ fourTermCancellationLine s.poly) ∧
      (¬ fourTermCancellationLine s.poly →
        2 < s.r ∧ (s.m : ℚ) / ((s.r : ℚ) - 2) ≤ 3) := by
  obtain ⟨hr, hc, hm⟩ := fourTermPlane_logDegree_bounds_and_sharpness.1 s
  simp only [hg, Nat.cast_zero, mul_zero, zero_sub] at hc hm
  refine ⟨⟨fun h ↦ hc.mp (by omega), fun h ↦ by have := hc.mpr h; omega⟩, ?_⟩
  intro hn
  have hr' : 2 < s.r := by
    have := mt hc.mp hn
    omega
  have hd : 0 < (s.r : ℚ) - 2 := sub_pos.mpr (by exact_mod_cast hr')
  refine ⟨hr', (div_le_iff₀ hd).mpr ?_⟩
  have h := hm hn
  have h' : (s.m : ℚ) ≤ 3 * (-2 + (s.r : ℚ)) := by exact_mod_cast h
  linarith

end AbcDConjecture.Examples
