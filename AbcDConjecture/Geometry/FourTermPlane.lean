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
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
public import Mathlib.Algebra.MvPolynomial.Basic
import AbcDConjecture.Geometry.Plane.CubicMarks
import AbcDConjecture.Geometry.Plane.LineMarks
import AbcDConjecture.Geometry.Plane.PlaneBounds
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CoordinateRing
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Curves on the four-term plane -/

public section

namespace AbcDConjecture

open AbcDConjecture.Vojta.Unbounded.Four
open MvPolynomial (X)

/-- Lemma 6.1. Classification by log canonical degree and the cubic attaining equality in
`m ≤ 3 (2g - 2 + r)`. The cubic equation is dehomogenized at `a = 1`. -/
theorem fourTermPlane_logDegree_bounds_and_sharpness :
    (∀ s : Curve,
      let logDeg : ℤ := 2 * (s.g : ℤ) - 2 + (s.r : ℤ)
      2 ≤ s.r ∧ (logDeg ≤ 0 ↔ fourTermCancellationLine s.poly) ∧
        (¬fourTermCancellationLine s.poly → (s.m : ℤ) ≤ 3 * logDeg)) ∧
    ∃ s : Curve, s.poly = (1 + X 0 + X 1) ^ 3 - 27 * X 0 * X 1 ∧
      s.g = 0 ∧ s.m = 3 ∧ s.r = 3 := by
  refine ⟨fun s ↦ ?_, Plane.cubic_invariants⟩
  obtain ⟨hr, hb⟩ := Plane.plane_bounds s
  have hm := s.m_pos
  dsimp only
  refine ⟨hr, ?_⟩
  by_cases h : s.m = 1
  · obtain ⟨hg, he⟩ := Plane.line_marks s h
    rw [hg, h, ← he]
    omega
  · have hgt : 1 < s.m := by omega
    have hpos := hb hgt
    have hnc : ¬fourTermCancellationLine s.poly := by
      intro hc
      rcases hc with hc | hc | hc <;>
        have hd := MvPolynomial.totalDegree_add
          (R := AbcDConjecture.Transcendence.qbar) (σ := Fin 2)
      all_goals
        rw [Curve.m, hc] at hgt
      · have := hd 1 (X 0)
        simp at this
        omega
      · have := hd 1 (X 1)
        simp at this
        omega
      · have := hd (X 0) (X 1)
        simp at this
        omega
    exact ⟨⟨fun hbad ↦ False.elim (by omega), fun hc ↦ (hnc hc).elim⟩, fun _ ↦ hpos⟩

end AbcDConjecture
