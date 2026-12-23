/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Extended.Weights
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Transcendence.Basic
public import Mathlib.Algebra.BigOperators.Finprod
import AbcDConjecture.Extended.Granville.FullSpan
import AbcDConjecture.Geometry.Plane.Span
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CoordinateRing
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CurveField
import AbcDConjecture.Vojta.Unbounded.Four.Plane.Degree
import Mathlib.Algebra.BigOperators.Fin

/-! # Proposition 6.1 on the four-term plane -/

namespace AbcDConjecture.Extended

open Transcendence (qbar)
open Vojta.Unbounded.Four

/-- Proposition 6.1: the plane degree of any nonlinear four-term curve is bounded
using the actual orders of its four chart functions on the normalization. -/
public theorem four_nonlinear (s : Curve) (hm : 1 < s.m) :
    (s.m : ℤ) ≤ 3 * (2 * (s.g : ℤ) - 2) +
      ∑ᶠ R : Place qbar s.Fn, (weight (fun i ↦ R.ord (s.f i)) : ℤ) := by
  let : DivisorTheory.{0, 0} qbar := FunctionField.divisorTheory
  have hsum : ∑ i, s.f i = 0 := by simp [Curve.f, Fin.sum_univ_four, coords]
  have h := fullSpan_weight_bound (k := qbar) (n := 3) (by decide) s.f s.f_ne_zero hsum
    ((Plane.coordinate_span s).2 hm)
  simpa only [s.deg_lineDiv, Curve.g, show (Nat.choose 3 2 : ℤ) = 3 by decide] using h

end AbcDConjecture.Extended
