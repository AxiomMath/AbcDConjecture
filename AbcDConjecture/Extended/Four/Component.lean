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
public import AbcDConjecture.Geometry.CancellationLine
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
public import Mathlib.Algebra.BigOperators.Finprod
import AbcDConjecture.Extended.Four.Nonlinear
import AbcDConjecture.Extended.Local.Cap
import AbcDConjecture.Geometry.FourTermPlane
import AbcDConjecture.Geometry.Plane.LineMarks
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CoordinateRing
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.NormNum

/-! # Theorem 2: the three-layer degree bound on the relevant components -/

namespace AbcDConjecture.Extended

open Transcendence (qbar)
open Vojta.Unbounded.Four

/--
§6, Proof of Theorem 2 (Choice of `T`): for the minimal exception at a slope strictly greater
than one, a component that is not a cancellation line satisfies the three-layer inequality. -/
public theorem four_component {c : ℝ} (hc : 1 < c)
    (s : Curve) (hs : Box c s) (hn : ¬ fourTermCancellationLine s.poly) :
    (s.m : ℤ) ≤ 3 * (2 * (s.g : ℤ) - 2) +
      ∑ᶠ R : Place qbar s.Fn, (min 3 (weight (fun i ↦ R.ord (s.f i))) : ℤ) := by
  have hm : 1 < s.m := by
    by_contra h
    have hm₁ : s.m = 1 := by
      have := s.m_pos
      omega
    have hg := (Plane.line_marks s hm₁).1
    have hgeom := fourTermPlane_logDegree_bounds_and_sharpness.1 s
    have hpos : 0 < 2 * (s.g : ℤ) - 2 + (s.r : ℤ) :=
      lt_of_not_ge fun hlog ↦ hn (hgeom.2.1.mp hlog)
    have hr : 3 ≤ s.r := by omega
    have hr₁ : 1 ≤ (s.r : ℝ) - 2 := le_sub_iff_add_le.mpr (by norm_num; exact hr)
    have hbox : c * ((s.r : ℝ) - 2) ≤ 1 := by simpa [Box, hg, hm₁] using hs
    exact hc.not_ge ((le_mul_of_one_le_right (zero_le_one.trans hc.le) hr₁).trans hbox)
  have hcap (R : Place qbar s.Fn) :
      min 3 (weight (fun i ↦ R.ord (s.f i)) : ℤ) = (weight (fun i ↦ R.ord (s.f i)) : ℤ) :=
    min_eq_right (Int.ofNat_le.mpr (weight_bounds (n := 3) (fun i ↦ R.ord (s.f i))).2)
  simpa only [hcap] using four_nonlinear s hm

end AbcDConjecture.Extended
