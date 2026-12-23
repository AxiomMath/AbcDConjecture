/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.RingTheory.Valuation.Basic

/-!
# The valuation of a nonarchimedean absolute value

The Gauss norm is relative to a specified absolute value, without assuming a norm on the domain
ring.
-/

@[expose] public section

namespace AbcDConjecture.Transcendence.Gauss

open scoped NNReal

variable {A : Type*} [CommRing A] [Nontrivial A]

/-- Regard a nonarchimedean absolute value as a valuation with values in `ℝ≥0`. -/
def toValuation (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v) : Valuation A ℝ≥0 where
  toFun a := ⟨v a, v.nonneg a⟩
  map_zero' := NNReal.eq (map_zero v)
  map_one' := NNReal.eq (map_one v)
  map_mul' a b := NNReal.eq (map_mul v a b)
  map_add_le_max' a b := hv a b

end AbcDConjecture.Transcendence.Gauss
