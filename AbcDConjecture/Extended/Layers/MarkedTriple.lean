/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorTheory
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Fiber
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.MarkCount
import AbcDConjecture.Vojta.Unbounded.Four.ReducedDivisor
import AbcDConjecture.Vojta.Unbounded.Four.Sufficiency.Preimages
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Set.Card

/-! # A boundary-covering triple for the layer bound in Theorem 2 -/

namespace AbcDConjecture.Extended

open Transcendence (qbar)
open Vojta.Unbounded.Four
open Polynomial

variable {F : Type} [Field F] [Algebra qbar F] [IsCurve qbar F]

private def abc (y : F) : Fin 3 → F := ![-y, y - 1, 1]

private theorem abc_divisors [FinitenessOfSupport.{0, 0} qbar] {y : F} (hy : y ≠ 0)
    (hy1 : y - 1 ≠ 0) :
    lineDiv qbar (abc y) = poles y ∧
      marks qbar (abc y) = {P | P.value y ∈ ({some 0, some 1, none} : Set _)} := by
  have hline : lineDiv qbar (abc y) = poles y := by
    ext P
    have lo := neg_ord_le_lineDiv (abc y) P
    have hi := exists_neg_ord_eq_lineDiv (abc y) P
    have hsub := P.min_ord_sub_le hy1
    rw [poles_apply]
    simp [abc, Fin.forall_fin_succ, Fin.exists_fin_succ] at lo hi hsub ⊢
    omega
  refine ⟨hline, ?_⟩
  ext P
  rw [mem_marks_iff, hline, poles_apply]
  simp [abc, Fin.exists_fin_succ, P.value_eq_iff_van, P.van_iff hy, P.van_iff hy1]
  omega

/-- For the single-layer bound leading to inequality (8), the marks added to cover a prescribed
layer cost at most the excess of the triple's line degree over the layer's log-canonical degree. -/
public theorem layer_triple {F : Type} [Field F]
    [Algebra qbar F] [IsCurve qbar F] (S : Finset (Place qbar F)) :
    ∃ (t : Fin 3 → F) (V : Divisor qbar F), (∀ i, t i ≠ 0) ∧ ∑ i, t i = 0 ∧ 0 ≤ V ∧
      marks qbar t ⊆ (S : Set (Place qbar F)) ∪ V.support ∧
      2 * (genus qbar F : ℤ) - 2 + S.card ≤ deg (lineDiv qbar t) - deg V := by
  classical
  let : FunctionFieldTheory.{0, 0} qbar := functionFieldTheory qbar
  obtain ⟨x, hx⟩ := exists_nonconstant (k := qbar) F
  obtain ⟨f, hf, h⟩ := counted_pullback hx S.finite_toSet
  have hy := hx.aeval hf
  have hy1 : aeval x f - 1 ≠ 0 := by simpa using (hy.sub_algebraMap 1).ne_zero
  obtain ⟨hline, hmarks⟩ := abc_divisors hy.ne_zero hy1
  simp only [Place.value_aeval _ x hf] at hmarks
  rw [← hmarks] at h
  obtain ⟨hS, hcount⟩ := h
  have hfinite := marks_finite (k := qbar) (abc (aeval x f))
  have hextra := hfinite.sdiff (t := (S : Set (Place qbar F)))
  refine ⟨abc (aeval x f), Finsupp.indicator hextra.toFinset (fun _ _ ↦ 1),
    ?_, ?_, indicator_one_nonneg _, ?_, ?_⟩
  · simp [abc, Fin.forall_fin_succ, hy.ne_zero, hy1]
  · simp [abc, Fin.sum_univ_three, add_assoc]
  · rw [support_indicator_one, Set.Finite.coe_toFinset, Set.union_sdiff_cancel hS]
  · rw [deg_indicator_one, ← Set.ncard_eq_toFinset_card _ hextra, Set.cast_ncard_sdiff hS hfinite,
      Set.ncard_coe_finset, hline, deg_poles, fdeg_aeval, Nat.cast_mul]
    omega

end AbcDConjecture.Extended
