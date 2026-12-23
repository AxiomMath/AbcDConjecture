/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Extended.Layers.OrderLayer
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin

/-! # The truncated degree sum in inequality (8) -/

namespace AbcDConjecture.Extended

open Vojta.Unbounded.Four

attribute [local instance] FunctionField.divisorTheory

/-- Counting by points or by layers gives the same truncated degree sum in the coefficient of
inequality (8). -/
public theorem layer_degrees {k F : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurve k F]
    {n : ℕ} (x : Fin (n + 1) → F) (T : ℕ) :
    (∑ j : Fin T, ((orderLayer (k := k) x j.val).card : ℤ)) =
      ∑ᶠ R : Place k F, (min T (weight (fun i ↦ R.ord (x i))) : ℤ) := by
  classical
  let U := Finset.univ.biUnion (fun i ↦ (divs (k := k) (x i)).support)
  let e (R : Place k F) := weight (fun i ↦ R.ord (x i))
  have hzero (R : Place k F) (hR : R ∉ U) : e R = 0 := by
    have hord (i) : R.ord (x i) = 0 := by
      rw [← divs_apply (k := k)]
      exact Finsupp.notMem_support_iff.mp (fun hi ↦ hR (Finset.mem_biUnion.mpr ⟨i, by simp, hi⟩))
    simp only [e, hord, weight, Function.comp_apply, sub_self, Int.toNat_zero, zero_add]
    apply Finset.sum_eq_zero
    intro j _
    apply Nat.eq_zero_of_le_zero
    exact Finset.inf'_le (fun i : Fin (j.val + 1) ↦ i.val) (Finset.mem_univ 0)
  change ∑ j : Fin T, ((U.filter fun R ↦ j.val < e R).card : ℤ) = ∑ᶠ R, min (T : ℤ) (e R)
  rw [finsum_eq_finsetSum_of_support_subset _ (s := U)]
  · simp_rw [Finset.natCast_card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [← Finset.natCast_card_filter, Fin.card_filter_val_lt]
    omega
  · intro R hR
    by_contra hn
    exact hR (by simp [hzero R hn])

end AbcDConjecture.Extended
