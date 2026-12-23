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
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import AbcDConjecture.Vojta.Unbounded.Four.MarkCount
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert

/-! # Individual coordinate divisors of a projective tuple -/

public section

open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Plane

attribute [local instance] FunctionField.divisorTheory

/-- Degree and support counts for basepoint-free coordinates, and their behavior under
coordinatewise powers followed by constant rescaling. -/
theorem coordinate_divisors {K F ι : Type*}
    [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [IsCurve K F]
    [Finite ι] [Nonempty ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    let H := lineDiv K x
    (∀ i, 0 ≤ H + divs (k := K) (x i) ∧ deg (H + divs (x i)) = deg H) ∧
    ((∃ i j, Nonconstant K (x i / x j)) → 0 < deg H ∧ 2 ≤ (marks K x).ncard) ∧
    ∀ (n : ℕ), 0 < n → ∀ (c : ι → Kˣ),
      let u := fun i ↦ algebraMap K F (c i : K) * x i ^ n
      lineDiv K u = n • H ∧
      ∀ j, (({P : Place K F | ∃ i, P.ord (u i) < P.ord (u j)}.ncard : ℕ) : ℤ) ≤ deg H := by
  intro H
  let D := fun i ↦ H + divs (k := K) (x i)
  have heff (j : ι) : 0 ≤ D j := lineDiv_add_divs_nonneg x j
  have hDdeg (j : ι) : deg (D j) = deg H := by
    simp only [D, map_add, deg_divs, add_zero]
  have hcoeff {P : Place K F} {i j : ι} (hij : P.ord (x i) < P.ord (x j)) :
      0 < D j P := by
    change 0 < H P + divs (x j) P
    rw [divs_apply, ← neg_lt_iff_pos_add]
    exact (neg_lt_neg hij).trans_le (neg_ord_le_lineDiv x P i)
  refine ⟨fun j ↦ ⟨heff j, hDdeg j⟩, ?_, ?_⟩
  · rintro ⟨i, j, hij⟩
    obtain ⟨P, hP⟩ := hij.exists_pole
    obtain ⟨Q, hQ⟩ := hij.exists_zero
    rw [P.ord_div (hx i) (hx j), sub_neg] at hP
    rw [Q.ord_div (hx i) (hx j), sub_pos] at hQ
    have hne : P ≠ Q := fun h ↦ hP.not_gt (h ▸ hQ)
    have hmem : ({P, Q} : Set (Place K F)) ⊆ marks K x := by
      intro R hR
      rcases Set.mem_insert_iff.mp hR with rfl | hR
      · exact ⟨i, j, hP.ne⟩
      · obtain rfl := Set.mem_singleton_iff.mp hR
        exact ⟨j, i, hQ.ne⟩
    refine ⟨?_, ?_⟩
    · rw [← hDdeg j]
      exact (hcoeff hP).trans_le (coeff_le_deg (heff j) P)
    · simpa only [Set.ncard_pair hne] using Set.ncard_le_ncard hmem (marks_finite x)
  · intro n hn c u
    have hu (P : Place K F) (i : ι) : P.ord (u i) = (n : ℤ) * P.ord (x i) := by
      change P.ord (algebraMap K F (c i : K) * x i ^ n) = _
      rw [P.ord_C_mul (c i).ne_zero, P.ord_pow]
    constructor
    · ext P
      rw [Finsupp.nsmul_apply, nsmul_eq_mul]
      obtain ⟨i, hi⟩ := exists_neg_ord_eq_lineDiv u P
      obtain ⟨j, hj⟩ := exists_neg_ord_eq_lineDiv x P
      have hscale (a : ι) : -P.ord (u a) = (n : ℤ) * -P.ord (x a) := by
        rw [hu, mul_neg]
      apply le_antisymm
      · rw [← hi, hscale]
        exact mul_le_mul_of_nonneg_left (neg_ord_le_lineDiv x P i) (Int.natCast_nonneg n)
      · rw [show H P = _ from hj.symm, ← hscale]
        exact neg_ord_le_lineDiv u P j
    · intro j
      have hsub : {P : Place K F | ∃ i, P.ord (u i) < P.ord (u j)} ⊆
          ((D j).support : Set (Place K F)) := by
        rintro P ⟨i, hi⟩
        rw [hu, hu, mul_lt_mul_iff_right₀ (Int.natCast_pos.mpr hn)] at hi
        exact Finsupp.mem_support_iff.mpr (hcoeff hi).ne'
      have hc := Set.ncard_le_ncard hsub (D j).support.finite_toSet
      rw [Set.ncard_coe_finset] at hc
      rw [← hDdeg j]
      exact (Int.ofNat_le.mpr hc).trans (support_card_le_deg (heff j))

end AbcDConjecture.Plane
