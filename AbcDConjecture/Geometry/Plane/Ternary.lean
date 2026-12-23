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
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Geometry.FunctionFieldBounds
import AbcDConjecture.Geometry.Plane.RefinedPowerBounds
import Mathlib.Algebra.Group.Int.Defs

/-! # Function-field obstruction for a three-coordinate projection -/

public section

open scoped BigOperators
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Plane

/-- Low-genus solutions of a ternary equation of powers have constant projective ratios. -/
theorem ternary_constant {K F : Type*}
    [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [IsCurve K F]
    (hg : genus K F ≤ 1) {n : ℕ} (hn : 3 < n) (a : Fin 3 → Kˣ) (x : Fin 3 → F)
    (hs : ∑ i, algebraMap K F (a i : K) * x i ^ n = 0) :
    ∀ i j, x j ≠ 0 → ¬ Nonconstant K (x i / x j) := by
  refine ternary_constant_of_refined_estimate (fun u hu hsum hrank ↦ ?_) hg hn a x hs
  simpa only [Nat.cast_ofNat, Int.reduceSub, one_mul] using
    (functionFieldBounds K F 2 (by decide) u hu hsum hrank).2

end AbcDConjecture.Plane
