/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Semigroup
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Exponentiating a height inequality with a reciprocal slope -/

namespace AbcDConjecture.Threshold

/-- A logarithmic bound with slope `1 / e` gives a multiplicative bound with exponent `e`. -/
public theorem exponentiate {h r e b : ℝ}
    (hh : 0 < h) (hr : 0 < r) (he : 0 < e)
    (hlog : (1 / e) * Real.log h ≤ Real.log r + b) :
    h ≤ Real.exp (e * b) * r ^ e := by
  rw [Real.rpow_def_of_pos hr, ← Real.exp_add, ← Real.log_le_iff_le_exp hh]
  rw [one_div_mul_eq_div, div_le_iff₀' he, mul_add, add_comm (e * Real.log r),
    mul_comm e (Real.log r)] at hlog
  exact hlog

end AbcDConjecture.Threshold
