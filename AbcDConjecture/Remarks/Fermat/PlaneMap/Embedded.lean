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
public import AbcDConjecture.Geometry.Plane.Surface
public import AbcDConjecture.Remarks.Fermat.Curves.Generic
public import AbcDConjecture.Remarks.Fermat.Curves.Projection
public import AbcDConjecture.Remarks.Fermat.PlaneMap.Diagonal.Integral
public import AbcDConjecture.Remarks.Fermat.PlaneMap.Diagonal.Model
public import AbcDConjecture.Remarks.Fermat.PlaneMap.Projection
public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import AbcDConjecture.Vojta.Statements
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import all AbcDConjecture.Remarks.Fermat.Curves.Projection
import AbcDConjecture.Remarks.Fermat.PlaneMap.ChartLift
import AbcDConjecture.Remarks.Fermat.PlaneMap.Diagonal
import AbcDConjecture.Remarks.Fermat.PlaneMap.FieldRange
import AbcDConjecture.Remarks.Fermat.PlaneMap.FiniteDominance
import AbcDConjecture.Remarks.Fermat.PlaneMap.Rechart
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Erase

/-! # The diagonal projection of an embedded integral curve -/

public section

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.Plane
open AbcDConjecture.Vojta.Geometry (mapFn)
open AbcDConjecture.Vojta.Unbounded.Four
open scoped BigOperators

namespace AbcDConjecture.Remarks.Fermat

/-- In the zero-coordinate and three-term cases the coordinate projection of the embedded
integral curve is finite and surjective onto a diagonal plane curve. Its degree is computed
using the actual pullback of the generic stalk, and the source has the corresponding genus
bound. -/
theorem exists_finite_diagonal_projection {K : Type}
    [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} {a : Fin 4 → Kˣ} (hn : 3 ≤ n) (C : Vojta.Curve (signedSurface n a)) (l : Fin 4) :
    letI := C.integral
    letI := C.closed
    letI := LogDet.fieldScalars (C.i ≫ signedSurfaceToSpec n a)
    let x := genericSurfaceCoordinates C.i
    x l = 0 ∨ ThreeTermRelation (K := K) n x l →
      ∃ (b : Fin 3 → Kˣ) (p : C.C ⟶ diagonalCurve n b),
        p ≫ diagonalCurveι n b = C.i ≫ coordinateProjection n a l (by omega) ∧ IsFinite p ∧
        ∃ hp : Surjective p,
          letI := hp
          letI := diagonalCurve_isIntegral n (by omega) b
          letI := (mapFn p).hom.toAlgebra
          (n : ℤ) * (Module.finrank (diagonalCurve n b).functionField C.C.functionField : ℤ) =
            deg (lineDiv K x) ∧
          ((n : ℤ) - 3) * deg (lineDiv K x) ≤ 2 * (genus K C.C.functionField : ℤ) - 2 := by
  let := C.integral
  let := C.closed
  let π := C.i ≫ signedSurfaceToSpec n a
  let := LogDet.fieldScalars π
  let x := genericSurfaceCoordinates C.i
  change (x l = 0 ∨ ThreeTermRelation (K := K) n x l) → _
  intro hplane
  have hn₀ : 0 < n := by omega
  let := isCurve_signedSurface hn₀ C
  obtain ⟨d, hd, _, hsum, _, ev, hev, hpt⟩ := genericSurfaceCoordinates_spec C.i
  change (∑ i, algebraMap K C.C.functionField (a i : K) * x i ^ n) = 0 at hsum
  obtain ⟨c, hc⟩ : ThreeTermRelation (K := K) n x l := by
    refine hplane.elim (fun hz ↦ ⟨a, ?_⟩) id
    have hs := Finset.sum_erase_add Finset.univ
      (fun i ↦ algebraMap K C.C.functionField (a i : K) * x i ^ n) (Finset.mem_univ l)
    simpa only [hz, zero_pow hn₀.ne', mul_zero, add_zero, hsum] using hs
  let b : Fin 3 → Kˣ := fun s ↦ c (l.succAbove s)
  let v : Fin 4 → C.C.functionField := fun i ↦ algebraMap K C.C.functionField (c i : K) * x i ^ n
  have hb : ∑ s, algebraMap K C.C.functionField (b s : K) * x (l.succAbove s) ^ n = 0 := by
    have h := Finset.sum_erase_add Finset.univ v (Finset.mem_univ l)
    change (∑ i ∈ Finset.univ.erase l, v i) = 0 at hc
    rw [hc, zero_add, Fin.sum_univ_succAbove v l] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  obtain ⟨i, r, j, _, _, ⟨hir, hij, hrj, hil, hrl, hjl⟩, hxj, _, _, _, _, _, hdegree, _, hslope⟩ :=
    diagonal_plane_projection hn a x hd hsum (genericSurfaceCoordinates_nonconstant hn₀ C) l hplane
  obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq_iff.mpr hil
  obtain ⟨r₀, hr₀⟩ := Fin.exists_succAbove_eq_iff.mpr hrl
  obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq_iff.mpr hjl
  have hxj₀ : x (l.succAbove j₀) ≠ 0 := by rwa [hj₀]
  obtain ⟨ev', hev', hpt'⟩ := generic_chart_at_nonzero C.i x hd hxj₀ ev hev hpt
  have hzero : ∑ s, algebraMap K C.C.functionField (b s : K) *
      (x (l.succAbove s) / x (l.succAbove j₀)) ^ n = 0 := by
    simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div, hb, zero_div]
  let L := retainedChartLift_of_ratios hn₀ C.i l j₀ b x hxj₀ ev' hev' hpt' hzero
  let D := diagonalCurve n b
  let p : C.C ⟶ D := L.hom
  let : IsIntegral D := diagonalCurve_isIntegral n hn₀ b
  have hfac : p ≫ diagonalCurveι n b = C.i ≫ coordinateProjection n a l hn₀ := L.fac
  have : IsFinite C.i := IsFinite.instOfIsClosedImmersion C.i
  have : IsFinite (coordinateProjection n a l hn₀) := coordinateProjection_isFinite n a l hn₀
  have : IsFinite (p ≫ diagonalCurveι n b) :=
    hfac.symm ▸ (inferInstance : IsFinite (C.i ≫ coordinateProjection n a l hn₀))
  have hp : IsFinite p := IsFinite.of_comp p (diagonalCurveι n b)
  have hsurj : Surjective p :=
    surjective_of_finite_between_curves p C.dim (diagonalCurve_properties n hn₀ b).2.2.2.1
  have hπ : p ≫ diagonalCurveToSpec n b = π := by
    rw [diagonalCurveToSpec, ← Category.assoc, hfac, Category.assoc,
      coordinateProjection_comp_toSpec]
  let i' : {s : Fin 3 // s ≠ j₀} := ⟨i₀, fun h ↦ hij (hi₀.symm.trans (h ▸ hj₀))⟩
  let r' : {s : Fin 3 // s ≠ j₀} := ⟨r₀, fun h ↦ hrj (hr₀.symm.trans (h ▸ hj₀))⟩
  have hir' : i' ≠ r' := fun h ↦ hir (hi₀.symm.trans
    ((congrArg (fun u : {s : Fin 3 // s ≠ j₀} ↦ l.succAbove u.val) h).trans hr₀))
  let t := x i / x j
  let y := x r / x j
  have ht : L.eval (Ideal.Quotient.mk _ (MvPolynomial.X i')) = t := by
    rw [L.eval_X]
    change x (l.succAbove i₀) / x (l.succAbove j₀) = t
    rw [hi₀, hj₀]
  have hy : L.eval (Ideal.Quotient.mk _ (MvPolynomial.X r')) = y := by
    rw [L.eval_X]
    change x (l.succAbove r₀) / x (l.succAbove j₀) = y
    rw [hr₀, hj₀]
  have hrange := diagonal_fieldRange_of_generic_chart p π hπ i' r' hir' L.eval t y
    L.generic_fac ht hy
  have hdim := finrank_mapFn_of_fieldRange_pair p π (diagonalCurveToSpec n b) hπ t y hrange
  refine ⟨b, p, L.fac, hp, hsurj, ?_, hslope⟩
  rw [hdim]
  exact hdegree

end AbcDConjecture.Remarks.Fermat
