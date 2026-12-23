/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Remarks.CurveHeightBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Logic.Equiv.Defs
import AbcDConjecture.Geometry.Plane.RefinedPowerBounds
import AbcDConjecture.Geometry.Plane.SignedPowerRelations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Set.Finite.Range
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Basic

/-! # The rank-three bound and the diagonal alternative for Fermat curves -/

public section

open scoped BigOperators
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Remarks

universe u v

variable {K : Type u} {F : Type v} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurve K F]

/-- The full-span estimate rules out nonconstant ternary solutions in genus at most one. -/
theorem ternary_constant_of_fullSpanCurveBounds (hF : FullSpanCurveBounds.{u, v})
    (hg : genus K F ≤ 1) {n : ℕ} (hn : 3 < n) (a : Fin 3 → Kˣ) (x : Fin 3 → F)
    (hs : ∑ i, algebraMap K F (a i : K) * x i ^ n = 0) :
    ∀ i j, x j ≠ 0 → ¬ Nonconstant K (x i / x j) := by
  refine Plane.ternary_constant_of_refined_estimate (fun y hy hsum hrank ↦ ?_) hg hn a x hs
  simpa only [Nat.cast_ofNat, Int.reduceSub, one_mul] using
    (hF K F 2 (by decide) y hy hsum hrank).2

omit [IsAlgClosed K] [CharZero K] [IsCurve K F] in
private theorem nonzero_of_rank_three (y : Fin 4 → F) (hs : ∑ i, y i = 0)
    (hr : Module.finrank K (Submodule.span K (Set.range y)) = 3) (j : Fin 4) : y j ≠ 0 := by
  intro hj
  let z (i : Fin 3) := y (j.succAbove i)
  have hsum : ∑ i, z i = 0 := by
    rw [Fin.sum_univ_succAbove y j, hj, zero_add] at hs
    exact hs
  have hle : Submodule.span K (Set.range y) ≤ Submodule.span K (Set.range z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hij : i = j
    · rw [hij, hj]
      exact Submodule.zero_mem _
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hij
      exact Submodule.subset_span ⟨l, rfl⟩
  let _ := Module.Finite.span_of_finite K (Set.finite_range z)
  have hdim := (Submodule.finrank_mono hle).trans (Plane.finrank_span_le_of_sum_eq_zero z hsum)
  omega

/-- In any genus, the individual-zero estimate gives the signed height bound for four
powers of rank three. A zero coordinate would leave three terms summing to zero, of rank
at most two. -/
theorem four_power_rank_three_bound (hF : FullSpanCurveBounds.{u, v})
    {n : ℕ} (hn : 0 < n) (a : Fin 4 → Kˣ) (x : Fin 4 → F)
    (hs : ∑ i, algebraMap K F (a i : K) * x i ^ n = 0)
    (hrank : Module.finrank K
      (Submodule.span K (Set.range fun i ↦ algebraMap K F (a i : K) * x i ^ n)) = 3) :
    ((n : ℤ) - 8) * deg (lineDiv K x) ≤ 6 * ((genus K F : ℤ) - 1) := by
  let y (i : Fin 4) := algebraMap K F (a i : K) * x i ^ n
  have hy := nonzero_of_rank_three y hs hrank
  have hx (i : Fin 4) : x i ≠ 0 := by
    intro hi
    exact hy i (by simp [y, hi, hn.ne'])
  exact Plane.four_power_bound_of_refined_estimate hn a x hx
    (hF K F 3 (by decide) y hy hs hrank).2

/-- In degree at least five and genus at most one, the signed powers either have rank
three with the refined height bound, or form two cancelling pairs. In the cancellation
case the coordinates are proportional in the same pairs and span a space of rank two. -/
theorem four_power_rank_three_or_diagonal (hF : FullSpanCurveBounds.{u, v})
    (hg : genus K F ≤ 1) {n : ℕ} (hn : 5 ≤ n) (a : Fin 4 → Kˣ) (x : Fin 4 → F)
    (hs : ∑ i, algebraMap K F (a i : K) * x i ^ n = 0)
    (hnc : ∃ i j, x j ≠ 0 ∧ Nonconstant K (x i / x j)) :
    let y := fun i ↦ algebraMap K F (a i : K) * x i ^ n
    (Module.finrank K (Submodule.span K (Set.range y)) = 3 ∧
      ((n : ℤ) - 8) * deg (lineDiv K x) ≤ 6 * ((genus K F : ℤ) - 1)) ∨
    (Module.finrank K (Submodule.span K (Set.range x)) = 2 ∧
      ∃ p : Equiv.Perm (Fin 4), y (p 0) + y (p 1) = 0 ∧ y (p 2) + y (p 3) = 0 ∧
        ∃ c d : K, c • x (p 1) = x (p 0) ∧ d • x (p 3) = x (p 2)) := by
  intro y
  have hpos : 0 < n := by omega
  by_cases hr : Module.finrank K (Submodule.span K (Set.range y)) = 3
  · exact Or.inl ⟨hr, four_power_rank_three_bound hF hpos a x hs hr⟩
  · have hle := Plane.finrank_span_le_of_sum_eq_zero (K := K) y hs
    obtain ⟨hx, htr⟩ := four_nonzero_and_triple_obstruction hpos
      (ternary_constant_of_fullSpanCurveBounds hF hg (by omega : 3 < n)) a x hs hnc
    have hr₂ : Module.finrank K (Submodule.span K (Set.range y)) ≤ 2 := by omega
    exact Or.inr (cancelling_pairs_of_four_power_rank_le_two hpos a x hx hnc htr hs hr₂)

end AbcDConjecture.Remarks
