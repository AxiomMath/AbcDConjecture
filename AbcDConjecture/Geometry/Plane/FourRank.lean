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
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Operations
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
import AbcDConjecture.Geometry.FunctionFieldBounds
import AbcDConjecture.Geometry.Plane.Effective
import AbcDConjecture.Geometry.Plane.RefinedPowerBounds
import AbcDConjecture.Geometry.Plane.SignedPowerRelations
import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Tactic.Linarith.Frontend

/-! # The refined zero-count obstruction to rank three -/

public section

open scoped BigOperators
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Plane

/-- Four nonzero signed powers in a low-genus curve field have rank at most two for
exponent at least nine. -/
theorem four_power_rank {K F : Type*}
    [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [IsCurve K F]
    (hg : genus K F ≤ 1) {n : ℕ} (hn : 9 ≤ n) (a : Fin 4 → Kˣ) (x : Fin 4 → F)
    (hx : ∀ i, x i ≠ 0) (hnc : ∃ i j, Nonconstant K (x i / x j))
    (hs : ∑ i, algebraMap K F (a i : K) * x i ^ n = 0) :
    Module.finrank K
      (Submodule.span K (Set.range fun i ↦ algebraMap K F (a i : K) * x i ^ n)) ≤ 2 := by
  let u (i : Fin 4) := algebraMap K F (a i : K) * x i ^ n
  change Module.finrank K (Submodule.span K (Set.range u)) ≤ 2
  have hsum : ∑ i, u i = 0 := hs
  have hrank := finrank_span_le_of_sum_eq_zero (K := K) u hsum
  by_contra h
  have hrank3 : Module.finrank K (Submodule.span K (Set.range u)) = 3 := by omega
  have hu (i : Fin 4) : u i ≠ 0 :=
    mul_ne_zero ((map_ne_zero (algebraMap K F)).mpr (a i).ne_zero) (pow_ne_zero _ (hx i))
  have hb := four_power_bound_of_refined_estimate (by omega : 0 < n) a x hx
    (functionFieldBounds K F 3 (by decide) u hu hsum hrank3).2
  have hpos : 0 < deg (lineDiv K x) := ((coordinate_divisors (K := K) x hx).2.1 hnc).1
  have hnZ : 0 < (n : ℤ) - 8 := by omega
  have hgZ : (genus K F : ℤ) ≤ 1 := by exact_mod_cast hg
  have hp := mul_pos hnZ hpos
  linarith only [hb, hgZ, hp]

end AbcDConjecture.Plane
