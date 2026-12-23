/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Examples.Families
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Tauto

/-! # Homogeneous identities and their marked parameters -/

public section

open scoped BigOperators

namespace AbcDConjecture.Examples

/-- Each binary family lies on its zero-sum hyperplane, over any commutative ring. -/
theorem homogeneous_identities
    {R : Type*} [CommRing R] (a b : R) :
    (∑ i, cubicTuple a b i) = 0 ∧ (∑ i, quinticTuple a b i) = 0 ∧
      (∑ i, conicTuple a b i) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [cubicTuple, quinticTuple, conicTuple, Fin.sum_univ_succ] <;> ring

/-- In homogeneous parameters the boundary of every family is supported on
`a = 0`, `b = 0` and `a + b = 0`. -/
theorem coordinate_boundary
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (a b : R) :
    ((∏ i, cubicTuple a b i) = 0 ↔ a = 0 ∨ b = 0 ∨ a + b = 0) ∧
      ((∏ i, quinticTuple a b i) = 0 ↔ a = 0 ∨ b = 0 ∨ a + b = 0) ∧
      ((∏ i, conicTuple a b i) = 0 ↔ a = 0 ∨ b = 0 ∨ a + b = 0) := by
  simp [cubicTuple, quinticTuple, conicTuple, Fin.prod_univ_succ, mul_eq_zero]
  tauto

end AbcDConjecture.Examples
