/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import AbcDConjecture.Geometry.FunctionFieldBounds

/-! # Full-span tuples of functions on a curve -/

public section

namespace AbcDConjecture.Remarks

open scoped BigOperators
open Vojta.Unbounded.Four

universe u v

/-- The logarithmic and individual-zero estimates for a full-span relation. -/
@[expose] def FullSpanCurveBounds : Prop :=
  ∀ (k : Type u) (F : Type v) [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] [IsCurve k F] (n : ℕ), 2 ≤ n → ∀ (x : Fin (n + 1) → F),
    (∀ i, x i ≠ 0) → (∑ i, x i) = 0 →
    Module.finrank k (Submodule.span k (Set.range x)) = n →
    let m := deg (lineDiv k x)
    let r := (marks k x).ncard
    let g := genus k F
    let z := fun j ↦ Set.ncard {P : Place k F | ∃ i, P.ord (x i) < P.ord (x j)}
    m ≤ (n.choose 2 : ℤ) * (2 * g - 2 + r) ∧
      m ≤ (n - 1 : ℤ) * ((n : ℤ) * (g - 1 : ℤ) + ∑ j, (z j : ℤ))

/-- Full-span function-field tuples satisfy both estimates unconditionally. -/
theorem fullSpanCurveBounds : FullSpanCurveBounds.{u,v} := @functionFieldBounds.{u,v}

end AbcDConjecture.Remarks
