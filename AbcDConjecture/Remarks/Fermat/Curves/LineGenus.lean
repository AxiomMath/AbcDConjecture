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
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import AbcDConjecture.Vojta.Unbounded.Four.MarkCount
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
import AbcDConjecture.Geometry.Plane.Parameter
import AbcDConjecture.Geometry.Plane.SignedPowerRelations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Range
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases

/-! # The normalized genus of a projective line -/

public section

namespace AbcDConjecture.Remarks.Fermat

open Vojta.Unbounded.Four
open scoped IntermediateField

attribute [local instance] FunctionField.divisorTheory

/-- A normalized tuple of affine coordinates generating a curve field has positive hyperplane
height, even if some coordinates vanish identically. A pole of a nonconstant coordinate
contributes positively, while the coordinate one makes every coefficient nonnegative. -/
theorem degree_lineDiv_pos_of_normalized {K F ι : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurve K F] [Finite ι] [Nonempty ι] {x : ι → F} {j : ι}
    (hj : x j = 1) (hgen : IntermediateField.adjoin K (Set.range x) = ⊤) :
    0 < deg (lineDiv K x) := by
  have he : 0 ≤ lineDiv K x := fun P ↦ by
    change 0 ≤ lineDiv K x P
    simpa only [hj, Place.ord_one, neg_zero] using neg_ord_le_lineDiv x P j
  obtain ⟨r, hr⟩ := exists_nonconstant_of_adjoin_range hgen
  obtain ⟨P, hP⟩ := hr.exists_pole
  exact (neg_pos.mpr hP).trans_le ((neg_ord_le_lineDiv x P r).trans (coeff_le_deg he P))

/-- On a curve spanning a projective line, a nonconstant affine coordinate is a parameter:
together with `1` it spans all coordinates, which generate the entire function field. -/
theorem genus_zero_of_coordinate_span_le_two {K F ι : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] [IsCurve K F] [Finite ι] {x : ι → F}
    {j : ι} (hj : x j = 1) (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hr : Module.finrank K (Submodule.span K (Set.range x)) ≤ 2) : genus K F = 0 := by
  obtain ⟨i, hi⟩ := exists_nonconstant_of_adjoin_range hgen
  let E := K⟮x i⟯
  let b : Fin 2 → F := ![x i, 1]
  have hli : LinearIndependent K b := by
    apply linearIndependent_fin2.mpr
    refine ⟨one_ne_zero, fun c h ↦ hi ⟨c, ?_⟩⟩
    simpa [b, Algebra.smul_def] using h
  have hsub : Submodule.span K (Set.range b) ≤ Submodule.span K (Set.range x) := by
    apply Submodule.span_mono
    rintro _ ⟨s, rfl⟩
    fin_cases s
    · exact Set.mem_range_self i
    · exact ⟨j, hj⟩
  let _ := Module.Finite.span_of_finite K (Set.finite_range x)
  have heq := Submodule.eq_of_le_of_finrank_le hsub
    (by simpa only [finrank_span_eq_card hli, Fintype.card_fin] using hr)
  have hE : Submodule.span K (Set.range b) ≤ E.toSubalgebra.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    fin_cases s
    · exact IntermediateField.mem_adjoin_simple_self K _
    · exact E.one_mem
  have hgenE : E = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨s, rfl⟩
    exact hE (heq ▸ Submodule.subset_span (Set.mem_range_self s))
  exact (Plane.rational_parameter (x i) hi hgenE).1

end AbcDConjecture.Remarks.Fermat
