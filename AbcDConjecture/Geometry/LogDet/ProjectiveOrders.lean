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
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Preorder.Finsupp
import Mathlib.Order.SetNotation

/-! # Orders in a local projective normalization of a tuple -/

public section

open scoped BigOperators

namespace AbcDConjecture.LogDet

open Vojta.Unbounded.Four

/-- The line divisor is minus the least coordinate order; division by a minimizing coordinate
makes exactly the coordinates of larger order vanish. -/
theorem projective_orders {k F J : Type*} [Field k]
    [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurve k F] [Fintype J] [Nonempty J]
    (x : J → F) (hx : ∀ i, x i ≠ 0) :
    let a := fun P : Place k F ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ P.ord (x i)
    (∀ P, lineDiv k x P = -a P) ∧ deg (lineDiv k x) = -(∑ᶠ P, a P) ∧
      0 ≤ deg (lineDiv k x) ∧ (marks k x).Finite ∧
      ∀ (P : Place k F) (v : J), P.ord (x v) = a P →
        (∀ i, P.Reg (x i / x v) ∧ P.ord (x i / x v) = P.ord (x i) - a P) ∧
        (P ∈ marks k x ↔ ∃ i, 0 < P.ord (x i / x v)) := by
  classical
  intro a
  have : DivisorTheory k := FunctionField.divisorTheory
  have hdiv (P : Place k F) (i : J) : divs (x i) P = P.ord (x i) := divs_apply _ _
  have hmin (P : Place k F) (i : J) : a P ≤ P.ord (x i) :=
    Finset.inf'_le (fun j ↦ P.ord (x j)) (Finset.mem_univ i)
  have hcoeff (P : Place k F) : lineDiv k x P = -a P := by
    let : Fintype J := Fintype.ofFinite J
    let s := Finset.univ.sup' Finset.univ_nonempty (fun i : J ↦ -P.ord (x i))
    have hs : lineDiv k x P = s := by
      simpa only [lineDiv, s, Function.comp_def, Finsupp.neg_apply, hdiv] using
        (Finset.apply_sup'_eq_sup'_comp (f := fun i : J ↦ -divs (k := k) (x i))
          Finset.univ_nonempty (fun D : Divisor k F ↦ D P)
          (fun D E ↦ Finsupp.sup_apply D E P))
    rw [hs]
    refine le_antisymm ?_ ?_
    · exact (Finset.sup'_le_iff _ _).mpr fun i _ ↦ neg_le_neg (hmin P i)
    · have h : -s ≤ a P := by
        apply Finset.le_inf'
        intro i _
        have hi : -P.ord (x i) ≤ s :=
          Finset.le_sup'_of_le (fun j : J ↦ -P.ord (x j)) (Finset.mem_univ i) le_rfl
        simpa only [neg_neg] using neg_le_neg hi
      simpa only [neg_neg] using neg_le_neg h
  refine ⟨hcoeff, ?_, ?_, ?_, ?_⟩
  · have hfun : (fun P ↦ -a P) = ⇑(lineDiv k x) := funext fun P ↦ (hcoeff P).symm
    rw [deg_apply, ← finsum_neg_distrib, hfun]
    exact (finsum_eq_finsetSum_of_support_subset _
      (fun _ hP ↦ Finsupp.mem_support_iff.mpr hP)).symm
  · obtain ⟨j⟩ := ‹Nonempty J›
    have heff : 0 ≤ lineDiv k x + divs (x j) := by
      intro P
      rw [Finsupp.zero_apply, Finsupp.add_apply, hcoeff, hdiv, neg_add_eq_sub]
      exact sub_nonneg.mpr (hmin P j)
    simpa only [map_add, deg_divs, add_zero] using deg_nonneg heff
  · refine (Set.finite_iUnion (fun i : J ↦ (divs (k := k) (x i)).support.finite_toSet)).subset ?_
    rintro P ⟨i, j, hij⟩
    have hmem (l : J) (hl : P.ord (x l) ≠ 0) :
        P ∈ ⋃ i : J, (↑(divs (k := k) (x i)).support : Set (Place k F)) :=
      Set.mem_iUnion.mpr ⟨l, Finsupp.mem_support_iff.mpr (by simpa only [hdiv] using hl)⟩
    by_cases hi : P.ord (x i) = 0
    · exact hmem j (fun hj ↦ hij (hi.trans hj.symm))
    · exact hmem i hi
  · intro P v hv
    have hord (i : J) : P.ord (x i / x v) = P.ord (x i) - a P := by rw [P.ord_div (hx i) (hx v), hv]
    refine ⟨fun i ↦ ⟨(P.reg_div_iff (hx i) (hx v)).mpr (hv.trans_le (hmin P i)), hord i⟩, ?_⟩
    change (∃ i j, P.ord (x i) ≠ P.ord (x j)) ↔ _
    simp only [hord, sub_pos]
    constructor
    · rintro ⟨i, j, hij⟩
      rcases hij.lt_or_gt with h | h
      · exact ⟨j, (hmin P i).trans_lt h⟩
      · exact ⟨i, (hmin P j).trans_lt h⟩
    · rintro ⟨i, hi⟩
      exact ⟨v, i, (hv.trans_lt hi).ne⟩

end AbcDConjecture.LogDet
