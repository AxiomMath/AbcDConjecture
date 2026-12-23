/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Gauge.Basic
public import AbcDConjecture.Transcendence.Arith.Gauge.NF
public import AbcDConjecture.Transcendence.Arith.Place.Defs
import AbcDConjecture.Transcendence.Arith.Place.Product
import AbcDConjecture.Transcendence.Arith.Place.Value
public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.LocalPenalty
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Ramification
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.NumberTheory.NumberField.Basic

/-! # Local costs of separated charts
-/

public section

namespace AbcDConjecture.Vojta.Unbounded.Switch

open AbcDConjecture.Vojta.Geometry AbcDConjecture.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]

/-- A strict increase in absolute value increases its logarithm by at least one local step. -/
lemma log_add_step_le {v : Place K} {x y : K}
    (hx : x ≠ 0) (h : v.abv x < v.abv y) :
    Real.log (v.abv x) + ArithmeticJacobian.step v ≤ Real.log (v.abv y) := by
  have hx' := v.abv.pos hx
  cases v with
  | inf v => exact (add_zero _).trans_le (Real.log_le_log hx' h.le)
  | fin v =>
    simp only [Place.abv_fin] at hx' h ⊢
    have hdiv : v.step ≤ v.abv (y / x) := by
      rw [← not_lt, v.abv_lt_step_iff, not_le, map_div₀, one_lt_div hx']
      exact h
    rw [map_div₀, le_div_iff₀' hx'] at hdiv
    rw [ArithmeticJacobian.step_eq_log, ← Real.log_mul hx'.ne' v.step_pos.ne']
    exact Real.log_le_log (mul_pos hx' v.step_pos) hdiv

variable (K)

/-- The mean of an error pulled back from the places of `ℚ` is independent of the number field. -/
lemma hasMean_base (C : Option Nat.Primes →₀ ℝ) :
    Gauge.HasMean (fun v : Place K => C v.base) (∑ᶠ b, C b) :=
  ⟨Place.hasFiniteSupport_base C.hasFiniteSupport, Place.weighted_base K C.hasFiniteSupport⟩

end AbcDConjecture.Vojta.Unbounded.Switch
