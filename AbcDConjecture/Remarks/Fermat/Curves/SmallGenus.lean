/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.LogDet.SchemeData
public import AbcDConjecture.Geometry.Plane.ChartDefs
public import AbcDConjecture.Remarks.CurveHeightBounds
public import AbcDConjecture.Remarks.Fermat.Curves.DiagonalScheme
public import AbcDConjecture.Remarks.Fermat.Curves.Generic
public import AbcDConjecture.Remarks.Fermat.Curves.Genus
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Statements
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
import AbcDConjecture.Geometry.Plane.GenericSubvariety
import AbcDConjecture.Geometry.Plane.SignedPowerRelations
import AbcDConjecture.Geometry.Threshold.MarkedLine
import AbcDConjecture.Remarks.Fermat.Curves.Diagonal
import AbcDConjecture.Remarks.Fermat.Curves.LineGenus
import AbcDConjecture.Remarks.Fermat.Curves.RankBound
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Tactic.Linarith.Frontend

/-! # Low-genus integral closed curves on a signed Fermat surface -/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial
open AbcDConjecture.Plane
open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Remarks.Fermat

/-- In degree at least five, an integral closed curve of genus at most one is an actual
closed diagonal line, or its signed powers have rank three and satisfy the refined height
bound on the generic coordinate tuple. -/
theorem low_genus_curve_alternatives {n : ℕ}
    {a : Fin 4 → qbarˣ} (hF : FullSpanCurveBounds.{0, 0}) (hn : 5 ≤ n)
    (C : Vojta.Curve (signedSurface n a)) (hg : curveGenus (signedSurfaceToSpec n a) C ≤ 1) :
    letI := C.integral
    letI := C.closed
    letI := LogDet.fieldScalars (C.i ≫ signedSurfaceToSpec n a)
    let x := genericSurfaceCoordinates C.i
    let u := fun i ↦ algebraMap qbar C.C.functionField (a i : qbar) * x i ^ n
    (∃ D : DiagonalData n a, Set.range C.i = Set.range (diagonalLine D)) ∨
      (Module.finrank qbar (Submodule.span qbar (Set.range u)) = 3 ∧
        ((n : ℤ) - 8) * deg (lineDiv qbar x) ≤
          6 * ((curveGenus (signedSurfaceToSpec n a) C : ℤ) - 1)) := by
  let _ := C.integral
  let _ := C.closed
  let _ := LogDet.fieldScalars (C.i ≫ signedSurfaceToSpec n a)
  have hn₀ : 0 < n := by omega
  let _ := isCurve_signedSurface hn₀ C
  let x := genericSurfaceCoordinates C.i
  obtain ⟨_, _, _, hsum, heval, _⟩ := genericSurfaceCoordinates_spec C.i
  rcases four_power_rank_three_or_diagonal hF hg hn a x hsum
    (genericSurfaceCoordinates_nonconstant hn₀ C) with h | ⟨_, p, h₁, h₂, _⟩
  · exact Or.inr h
  · obtain ⟨D, _, hsub⟩ :=
      (exists_diagonalLine_iff_paired_cancel hn₀ (Set.range C.i) x heval p).mpr ⟨h₁, h₂⟩
    let _ := Threshold.projectiveLine_integral qbar
    exact Or.inl ⟨D, Plane.range_eq_of_closed_of_dim_eq (IsClosedImmersion.isClosedEmbedding C.i)
      (IsClosedImmersion.isClosedEmbedding (diagonalLine D)) C.dim
      (Threshold.projectiveLine_dim qbar) hsub⟩

/-- An integral closed curve equal to a diagonal line has geometric genus zero. -/
theorem curveGenus_eq_zero_of_diagonal {n : ℕ} {a : Fin 4 → qbarˣ} (hn : 0 < n)
    (C : Vojta.Curve (signedSurface n a)) (D : DiagonalData n a)
    (hD : Set.range C.i = Set.range (diagonalLine D)) :
    curveGenus (signedSurfaceToSpec n a) C = 0 := by
  let _ := C.integral
  let _ := C.closed
  let _ := LogDet.fieldScalars (C.i ≫ signedSurfaceToSpec n a)
  let _ := isCurve_signedSurface hn C
  let x := genericSurfaceCoordinates C.i
  obtain ⟨j, hj, hgen, _, heval, _⟩ := genericSurfaceCoordinates_spec C.i
  obtain ⟨hc, hd⟩ := (subset_diagonalLine_iff (Set.range C.i) x heval D).mp hD.le
  have hratio (r s : Fin 4) (c : qbar) (h : aeval x (diagonalEquation r s c) = 0) :
      c • x s = x r := by
    have he : x r - algebraMap qbar C.C.functionField c * x s = 0 := by
      simpa only [diagonalEquation, map_sub, map_mul, aeval_X, aeval_C] using h
    exact (sub_eq_zero.mp he).symm
  have hr := finrank_eq_two_of_proportional_pairs x D.p
    (hratio _ _ _ hc) (hratio _ _ _ hd) (genericSurfaceCoordinates_nonconstant hn C)
  exact genus_zero_of_coordinate_span_le_two hj hgen hr.le

/-- On a degree-eight signed Fermat surface, the integral closed curves of geometric
genus zero are precisely the diagonal lines. -/
theorem genus_zero_iff_diagonal_degree_eight {a : Fin 4 → qbarˣ}
    (hF : FullSpanCurveBounds.{0, 0}) (C : Vojta.Curve (signedSurface 8 a)) :
    curveGenus (signedSurfaceToSpec 8 a) C = 0 ↔
      ∃ D : DiagonalData 8 a, Set.range C.i = Set.range (diagonalLine D) := by
  constructor
  · intro hg
    rcases low_genus_curve_alternatives hF (by decide : 5 ≤ 8) C (by omega) with h | ⟨_, h⟩
    · exact h
    · norm_num [hg] at h
  · rintro ⟨D, hD⟩
    exact curveGenus_eq_zero_of_diagonal (by decide) C D hD

end AbcDConjecture.Remarks.Fermat
