/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Fiber
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.MarkCount
import AbcDConjecture.Vojta.Unbounded.Four.ReducedDivisor
import AbcDConjecture.Vojta.Unbounded.Four.Sufficiency.Preimages
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Marked triples on a curve

A polynomial pullback covers the prescribed marks by the zeros, ones, and poles of a
single function. Its associated abc triple has a line divisor of sufficiently large degree
relative to the reduced divisor of the additional marks.
-/

namespace AbcDConjecture.Vojta.Unbounded.Four

open Polynomial

universe u v w

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F] [IsCurve k F]

private def abc (x : F) : Fin 3 → F := ![-x, x - 1, 1]

private theorem lineDiv_abc [FinitenessOfSupport.{u, v} k] {x : F} (hx : x - 1 ≠ 0) :
    lineDiv k (abc x) = poles x := by
  ext P
  have lo := neg_ord_le_lineDiv (abc x) P
  have hi := exists_neg_ord_eq_lineDiv (abc x) P
  have ord := P.min_ord_sub_le hx
  rw [poles_apply]
  simp [abc, Fin.forall_fin_succ, Fin.exists_fin_succ] at lo hi ord ⊢
  omega

private theorem marks_abc [FinitenessOfSupport.{u, v} k] {x : F}
    (hx : x ≠ 0) (hy : x - 1 ≠ 0) :
    marks k (abc x) = {P | P.value x ∈ ({some 0, some 1, none} : Set _)} := by
  ext P
  rw [mem_marks_iff, lineDiv_abc hy, poles_apply]
  simp [abc, Fin.exists_fin_succ, P.value_eq_iff_van, P.van_iff hx, P.van_iff hy]
  omega

/-- An abc triple whose marks contain the prescribed marks, with the line divisor degree
minus the degree of the extra marks bounded below by the log-genus expression. -/
public theorem exists_marked_triple [CharZero k] [IsAlgClosure ℚ k] [FunctionFieldTheory.{u, v} k]
    {ι : Type w} [Finite ι] [Nonempty ι] (z : ι → F) :
    ∃ (t : Fin 3 → F) (V : Divisor k F),
      (∀ i, t i ≠ 0) ∧ ∑ i, t i = 0 ∧ 0 ≤ V ∧ marks k t ⊆ marks k z ∪ V.support ∧
      2 * (genus k F : ℤ) - 2 + (marks k z).ncard ≤ deg (lineDiv k t) - deg V := by
  obtain ⟨x, hx⟩ := exists_nonconstant (k := k) F
  obtain ⟨f, hf, h⟩ := counted_pullback hx (marks_finite (k := k) z)
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  have hy := hx.aeval hf
  have hy1 : aeval x f - 1 ≠ 0 := by simpa using (hy.sub_algebraMap 1).ne_zero
  have eq := marks_abc (k := k) hy.ne_zero hy1
  simp only [Place.value_aeval _ x hf] at eq
  rw [← eq] at h
  obtain ⟨hs, hc⟩ := h
  have hm := marks_finite (k := k) (abc (aeval x f))
  have he := hm.sdiff (t := marks k z)
  refine ⟨abc (aeval x f), Finsupp.indicator he.toFinset (fun _ _ ↦ 1),
    ?_, ?_, indicator_one_nonneg _, ?_, ?_⟩
  · simp [abc, Fin.forall_fin_succ, hy.ne_zero, hy1]
  · simp [abc, Fin.sum_univ_three, add_assoc]
  · rw [support_indicator_one, Set.Finite.coe_toFinset, Set.union_sdiff_cancel hs]
  · rw [deg_indicator_one, ← Set.ncard_eq_toFinset_card _ he, Set.cast_ncard_sdiff hs hm,
      lineDiv_abc hy1, deg_poles, fdeg_aeval, Nat.cast_mul]
    omega

end AbcDConjecture.Vojta.Unbounded.Four
