/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Geometry.LogDet.CurveLog
import AbcDConjecture.Geometry.Plane.SignedPowerRelations

/-! # Introduction: Brownawell–Masser for a supplied set of places -/

public section

open scoped BigOperators

namespace AbcDConjecture.LogDet

open Vojta.Unbounded.Four

/-- Introduction, Brownawell–Masser: the height of a zero sum of `S`-units without a vanishing
proper subsum is bounded by `n.choose 2` times the positive part of the log degree. -/
theorem sUnit_height_le_choose_mul_max {k F : Type*} [Field k]
    [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurve k F] {n : ℕ}
    (S : Set (Place k F)) (hS : S.Finite) (x : Fin (n + 1) → F) (hx : ∀ i, x i ≠ 0)
    (hunit : ∀ P ∉ S, ∀ i, P.ord (x i) = 0) (hs : ∑ i, x i = 0)
    (hsub : NoVanishingSubsum Finset.univ x) :
    deg (lineDiv k x) ≤ (n.choose 2 : ℤ) * max 0 (2 * (genus k F : ℤ) - 2 + S.ncard) := by
  have hmarks : marks k x ⊆ S := by
    rintro P ⟨i, j, hij⟩
    by_contra hp
    exact hij ((hunit P hp i).trans (hunit P hp j).symm)
  have hr : ((marks k x).ncard : ℤ) ≤ S.ncard := Int.ofNat_le.mpr (Set.ncard_le_ncard hmarks hS)
  let q := Module.finrank k (Submodule.span k (Set.range x))
  have hq : q ≤ n := Plane.finrank_span_le_of_sum_eq_zero x hs
  let L := max 0 (2 * (genus k F : ℤ) - 2 + S.ncard)
  calc
    deg (lineDiv k x) ≤ (q.choose 2 : ℤ) * (2 * (genus k F : ℤ) - 2 + (marks k x).ncard) :=
      curve_logarithmic_bound (k := k) x hx hs hsub
    _ ≤ (q.choose 2 : ℤ) * L := mul_le_mul_of_nonneg_left
      ((add_le_add_right hr _).trans (le_max_right _ _)) (Int.natCast_nonneg _)
    _ ≤ (n.choose 2 : ℤ) * L := mul_le_mul_of_nonneg_right
      (Int.ofNat_le.mpr (Nat.choose_le_choose 2 hq)) (le_max_left _ _)

end AbcDConjecture.LogDet
