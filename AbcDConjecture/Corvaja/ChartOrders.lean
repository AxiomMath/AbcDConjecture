/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Fiber
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Orders in a rational subfield at a pole of its generator -/

namespace AbcDConjecture.Corvaja

open Vojta.Unbounded.Four
open scoped IntermediateField

/-- A rational function in a parameter of negative order has order a multiple of the
parameter's order. -/
public theorem parameter_order_dvd
    {k F : Type*} [Field k] [Field F] [Algebra k F] (O : Place k F) {t s : F}
    (ht : O.ord t < 0) (hs : s ≠ 0) (hm : s ∈ k⟮t⟯) : O.ord t ∣ O.ord s := by
  obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_simple_iff k s).mp hm
  rw [e] at hs ⊢
  obtain ⟨hp, hq⟩ := div_ne_zero_iff.mp hs
  rw [O.ord_div hp hq, O.ord_aeval_of_neg ht, O.ord_aeval_of_neg ht]
  exact dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)

end AbcDConjecture.Corvaja
