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
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Preorder.Finsupp
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Line divisor coefficients and counting marks

The marked places form the support of a sum of effective divisors. Counting the support
bounds the number of marks by the tuple size times the degree of its line divisor.
-/

public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four

universe u v w

variable {k : Type u} {F : Type v} {ι : Type w} [Field k] [Field F] [Algebra k F]
variable [Finite ι] [Nonempty ι] (x : ι → F) (P : Place k F)

/-- Bounding the line divisor is equivalent to bounding each negative principal divisor. -/
theorem lineDiv_le_iff {x : ι → F} {D : Divisor k F} :
    lineDiv k x ≤ D ↔ ∀ i, -divs (x i) ≤ D := by
  simp [lineDiv, Finset.sup'_le_iff]

/-- The line divisor dominates the negative principal divisor of each coordinate. -/
theorem neg_divs_le_lineDiv (i : ι) : -divs (x i) ≤ lineDiv k x :=
  lineDiv_le_iff.mp le_rfl i

/-- The line divisor plus the principal divisor of any coordinate is effective. -/
theorem lineDiv_add_divs_nonneg (i : ι) : 0 ≤ lineDiv k x + divs (x i) :=
  neg_le_iff_add_nonneg.mp (neg_divs_le_lineDiv x i)

variable [IsCurve k F]

section Support

variable [FinitenessOfSupport.{u, v} k]

/-- The line divisor coefficient bounds the negative order of every coordinate at the place. -/
theorem neg_ord_le_lineDiv (i : ι) : -P.ord (x i) ≤ lineDiv k x P := by
  simpa using neg_divs_le_lineDiv x i P

/-- At each place, some coordinate attains the negative order defining the line divisor. -/
theorem exists_neg_ord_eq_lineDiv : ∃ i, -P.ord (x i) = lineDiv k x P := by
  let := Fintype.ofFinite ι
  let val := fun D : Divisor k F ↦ D P
  let f := fun i ↦ -divs (k := k) (x i)
  have he : lineDiv k x P = Finset.univ.sup' Finset.univ_nonempty (val ∘ f) :=
    Finset.apply_sup'_eq_sup'_comp _ val fun _ _ ↦ Finsupp.sup_apply ..
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (val ∘ f)
  exact ⟨i, by rw [he, hi]; simp [val, f]⟩

/-- A place is marked exactly when a coordinate's negative order is less than the maximum. -/
theorem mem_marks_iff {x : ι → F} {P : Place k F} :
    P ∈ marks k x ↔ ∃ i, -P.ord (x i) < lineDiv k x P := by
  constructor
  · rintro ⟨i, j, h⟩
    rcases h.lt_or_gt with hij | hji
    · exact ⟨j, (neg_lt_neg hij).trans_le (neg_ord_le_lineDiv ..)⟩
    · exact ⟨i, (neg_lt_neg hji).trans_le (neg_ord_le_lineDiv ..)⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := exists_neg_ord_eq_lineDiv x P
    exact ⟨i, j, (neg_lt_neg_iff.mp (hi.trans_eq hj.symm)).ne.symm⟩

/-- The marked places are the support of the sum of the divisors of the coordinates as sections. -/
theorem marks_eq_support {ι : Type w} [Fintype ι] [Nonempty ι] (x : ι → F) :
    marks k x = ((∑ i, (lineDiv k x + divs (x i))).support : Set (Place k F)) := by
  ext P
  have h (i) : 0 ≤ (lineDiv k x + divs (k := k) (x i)) P := lineDiv_add_divs_nonneg x i P
  rw [mem_marks_iff, Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.finsetSum_apply,
    ← (Finset.sum_nonneg fun i _ ↦ h i).lt_iff_ne',
    Finset.sum_pos_iff_of_nonneg (fun i _ ↦ h i)]
  simp [neg_lt_iff_pos_add]

/-- A finite tuple has only finitely many marked places. -/
theorem marks_finite : (marks k x).Finite := by
  let := Fintype.ofFinite ι
  rw [marks_eq_support]
  exact Finset.finite_toSet _

end Support

variable [DivisorTheory.{u, v} k]

/-- The number of marked places is at most the tuple size times the degree of its line divisor. -/
theorem marks_ncard_le :
    ((marks k x).ncard : ℤ) ≤ (Nat.card ι : ℤ) * deg (lineDiv k x) := by
  let := Fintype.ofFinite ι
  rw [marks_eq_support, Set.ncard_coe_finset]
  exact (support_card_le_deg (Finset.sum_nonneg fun i _ ↦ lineDiv_add_divs_nonneg x i)).trans
    (by simp [Nat.card_eq_fintype_card])

end AbcDConjecture.Vojta.Unbounded.Four
