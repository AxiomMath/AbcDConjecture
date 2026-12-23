/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.FunctionFieldBounds
public import AbcDConjecture.Geometry.Plane.Effective
public import AbcDConjecture.Geometry.Plane.Span
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CoordinateRing
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CurveField
import AbcDConjecture.Vojta.Unbounded.Four.Plane.Degree
import Mathlib.Algebra.BigOperators.Fin

/-! # The marked-point lower bound and the nonlinear plane-curve estimate -/

public section

open AbcDConjecture.Vojta.Unbounded.Four
open AbcDConjecture.Transcendence (qbar)

namespace AbcDConjecture.Plane

/-- A nonconstant ratio supplies two marks, and full span supplies the degree inequality
away from lines. -/
theorem plane_bounds (s : Curve) : 2 ≤ s.r ∧
    (1 < s.m → (s.m : ℤ) ≤ 3 * (2 * (s.g : ℤ) - 2 + (s.r : ℤ))) := by
  let : DivisorTheory.{0, 0} qbar := FunctionField.divisorTheory
  obtain ⟨hnc, hspan⟩ := coordinate_span s
  refine ⟨((coordinate_divisors s.f s.f_ne_zero).2.1 hnc).2, fun h ↦ ?_⟩
  have hz : ∑ i, s.f i = 0 := by simp [Curve.f, Fin.sum_univ_four, coords]
  have hF := (functionFieldBounds qbar s.Fn 3 (by decide) s.f s.f_ne_zero hz (hspan h)).1
  rwa [s.deg_lineDiv] at hF

end AbcDConjecture.Plane
