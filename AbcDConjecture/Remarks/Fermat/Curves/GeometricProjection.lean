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
public import AbcDConjecture.Remarks.Fermat.Curves.DiagonalScheme
public import AbcDConjecture.Remarks.Fermat.Curves.Generic
public import AbcDConjecture.Remarks.Fermat.Curves.Genus
public import AbcDConjecture.Remarks.Fermat.Curves.Projection
public import AbcDConjecture.Remarks.Fermat.Curves.ProjectionPlane
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.FractionRing
import all AbcDConjecture.Remarks.Fermat.Curves.Projection
import AbcDConjecture.Geometry.Plane.SignedPowerRelations
import AbcDConjecture.Remarks.Fermat.Curves.Diagonal
import AbcDConjecture.Remarks.Fermat.Curves.LineGenus
import AbcDConjecture.Remarks.Fermat.Curves.RankBound
import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Plane projections and the uniform genus bound for closed Fermat curves -/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial
open AbcDConjecture.Transcendence (qbar)
open scoped BigOperators

namespace AbcDConjecture.Remarks.Fermat

open Plane Vojta.Unbounded.Four

variable {n : ℕ} {a : Fin 4 → qbarˣ}

/-- The hyperplane degree of a closed Fermat curve, read on its normalization from the
pole divisor of its normalized projective coordinates. -/
@[expose] noncomputable def signedCurveDegree (C : Vojta.Curve (signedSurface n a)) : ℤ :=
  letI := C.integral
  letI := C.closed
  letI := LogDet.fieldScalars (C.i ≫ signedSurfaceToSpec n a)
  deg (lineDiv qbar (genericSurfaceCoordinates C.i))

/-- An integral closed curve has positive hyperplane degree. -/
theorem signedCurveDegree_pos (hn : 0 < n) (C : Vojta.Curve (signedSurface n a)) :
    0 < signedCurveDegree C := by
  let _ := C.integral
  let _ := C.closed
  let _ := LogDet.fieldScalars (C.i ≫ signedSurfaceToSpec n a)
  let _ := isCurve_signedSurface hn C
  obtain ⟨j, hj, hgen, _⟩ := genericSurfaceCoordinates_spec C.i
  exact degree_lineDiv_pos_of_normalized hj hgen

/-- The three-term homogeneous equation using the coordinates other than `l`. -/
@[expose] noncomputable def threeTermEquation (n : ℕ) (l : Fin 4) (b : Fin 4 → qbarˣ) :
    MvPolynomial (Fin 4) qbar :=
  ∑ i ∈ Finset.univ.erase l, MvPolynomial.C (b i : qbar) * X i ^ n

/-- A coordinate vanishes on the entire curve, or the three retained powers satisfy an
equation whose three coefficients are all nonzero. -/
@[expose] def HasPlaneRelation (C : Vojta.Curve (signedSurface n a)) (l : Fin 4) : Prop :=
  Set.range C.i ⊆ surfaceZeroLocus n a (X l) ∨
    ∃ b : Fin 4 → qbarˣ, Set.range C.i ⊆ surfaceZeroLocus n a (threeTermEquation n l b)

/-- For an integral curve, either geometric equation can be tested on its chosen generic
coordinates. -/
theorem hasPlaneRelation_iff (C : Vojta.Curve (signedSurface n a)) (l : Fin 4) :
    letI := C.integral
    letI := C.closed
    letI := LogDet.fieldScalars (C.i ≫ signedSurfaceToSpec n a)
    let x := genericSurfaceCoordinates C.i
    HasPlaneRelation C l ↔ x l = 0 ∨ ThreeTermRelation (K := qbar) n x l := by
  let _ := C.integral
  let _ := C.closed
  let _ := LogDet.fieldScalars (C.i ≫ signedSurfaceToSpec n a)
  let x := genericSurfaceCoordinates C.i
  obtain ⟨_, _, _, _, test, _⟩ := genericSurfaceCoordinates_spec C.i
  have hzero : (Set.range C.i ⊆ surfaceZeroLocus n a (X l)) ↔ x l = 0 := by
    simpa only [aeval_X] using test (X l) 1 (isHomogeneous_X _ _)
  have hthree (b : Fin 4 → qbarˣ) :
      (Set.range C.i ⊆ surfaceZeroLocus n a (threeTermEquation n l b)) ↔
      (∑ i ∈ Finset.univ.erase l,
        algebraMap qbar C.C.functionField (b i : qbar) * x i ^ n) = 0 := by
    have hhom : (threeTermEquation n l b).IsHomogeneous n :=
      (homogeneousSubmodule (Fin 4) qbar n).sum_mem fun i _ ↦ isHomogeneous_C_mul_X_pow _ _ _
    simpa only [threeTermEquation, map_sum, map_mul, map_pow, aeval_C, aeval_X] using
      test (threeTermEquation n l b) n hhom
  exact or_congr hzero (exists_congr hthree)

/-- A chart of the plane projection, with the retained coordinates in the order `[Y : X : Z]`.
Its last coordinate specifies the denominator for the induced field map. -/
structure PlaneProjectionChart (C : Vojta.Curve (signedSurface n a)) (l : Fin 4) where
  /-- The three indices in the projected coordinates `[Y : X : Z]`. -/
  retained : Fin 3 ↪ Fin 4
  /-- The omitted index does not occur among the retained coordinates. -/
  avoids (i : Fin 3) : retained i ≠ l
  /-- The chart `Z ≠ 0` contains the generic point of the curve. -/
  denominator_ne_zero :
    letI := C.integral
    letI := C.closed
    genericSurfaceCoordinates C.i (retained 2) ≠ 0
  /-- Coefficient of `Z^n` in `Y^n = B * X^n + A * Z^n`. -/
  A : qbarˣ
  /-- Coefficient of `X^n` in `Y^n = B * X^n + A * Z^n`. -/
  B : qbarˣ

namespace PlaneProjectionChart

variable {C : Vojta.Curve (signedSurface n a)} {l : Fin 4} (P : PlaneProjectionChart C l)

/-- The defining projective plane equation associated to the chosen chart. -/
@[expose] noncomputable def equation : MvPolynomial (Fin 3) qbar :=
  diagonalPlaneEquation n (P.A : qbar) (P.B : qbar)

/-- Generic coordinate ratios of the actual coordinate projection. -/
@[expose] noncomputable def ratios :
    letI := C.integral
    Fin 3 → C.C.functionField :=
  letI := C.integral
  letI := C.closed
  fun i ↦ genericSurfaceCoordinates C.i (P.retained i) /
    genericSurfaceCoordinates C.i (P.retained 2)

/-- The affine coordinate ring on the plane image in the chart `Z = 1`. -/
abbrev imageRing := AdjoinRoot (diagonalChartEquation n (P.A : qbar) (P.B : qbar))

/-- The function field of the projected plane curve, using its affine chart. -/
abbrev imageField := FractionRing P.imageRing

/-- The affine plane chart is integral, making `imageField` its field of fractions. -/
theorem imageRing_isDomain (hn : 0 < n) : IsDomain P.imageRing := by
  let q := diagonalChartEquation n (P.A : qbar) (P.B : qbar)
  let _ : (Ideal.span {q}).IsPrime := Ideal.isPrime_span_singleton_of_prime
    (diagonalChartEquation_irreducible hn P.A.ne_zero P.B.ne_zero).prime
  exact inferInstanceAs (IsDomain (Polynomial (Polynomial qbar) ⧸ Ideal.span {q}))

/-- The dominant field pullback of the coordinate projection at the generic point. It has
the asserted degree as a field extension with the algebra structure induced by the map. -/
@[expose] def HasPullback : Prop :=
  letI := C.integral
  letI := LogDet.fieldScalars (C.i ≫ signedSurfaceToSpec n a)
  aeval P.ratios P.equation = 0 ∧
  ∃ φ : P.imageField →ₐ[qbar] C.C.functionField,
    φ (algebraMap P.imageRing P.imageField
      (AdjoinRoot.of _ Polynomial.X)) = P.ratios 1 ∧
    φ (algebraMap P.imageRing P.imageField
      (AdjoinRoot.root _)) = P.ratios 0 ∧
    letI := φ.toRingHom.toAlgebra
    Module.Finite P.imageField C.C.functionField ∧
    (Module.finrank P.imageField C.C.functionField : ℚ) = (signedCurveDegree C : ℚ) / n

end PlaneProjectionChart

private theorem coeff_ne_zero_of_jacobian (hn : 3 ≤ n) {A B : qbar}
    (hJac : ∀ w : Fin 3 → qbar, w ≠ 0 →
      ∃ m, aeval w (pderiv m (diagonalPlaneEquation n A B)) ≠ 0) : A ≠ 0 ∧ B ≠ 0 := by
  have hn' : n - 1 ≠ 0 := by omega
  constructor
  · intro hA
    obtain ⟨m, hm⟩ := hJac ![0, 0, 1] (fun h ↦ one_ne_zero (congrFun h 2))
    fin_cases m <;>
      simp [diagonalPlaneEquation, Derivation.leibniz, pderiv_X, hA, hn'] at hm
  · intro hB
    obtain ⟨m, hm⟩ := hJac ![0, 1, 0] (fun h ↦ one_ne_zero (congrFun h 1))
    fin_cases m <;>
      simp [diagonalPlaneEquation, Derivation.leibniz, pderiv_X, hB, hn'] at hm

/-- In the two plane cases, projecting the actual closed curve gives degree `h/n` on
function fields, and the pulled-back plane differential gives canonical slope at least
`n - 3` on the normalization. -/
theorem curve_projection_genus (hn : 3 ≤ n)
    (C : Vojta.Curve (signedSurface n a)) (l : Fin 4) (hplane : HasPlaneRelation C l) :
    (∃ P : PlaneProjectionChart C l, P.HasPullback) ∧
    (n : ℚ) - 3 ≤ (2 * (curveGenus (signedSurfaceToSpec n a) C : ℚ) - 2) /
      (signedCurveDegree C : ℚ) := by
  let _ := C.integral
  let _ := C.closed
  let _ := LogDet.fieldScalars (C.i ≫ signedSurfaceToSpec n a)
  let _ := isCurve_signedSurface (by omega : 0 < n) C
  let x := genericSurfaceCoordinates C.i
  obtain ⟨b, hb, _, hs, _, _⟩ := genericSurfaceCoordinates_spec C.i
  obtain ⟨i, r, j, A, B, ⟨hir, hij, hrj, hil, hrl, hjl⟩, hj,
    _, _, _, hJac, heq, ⟨e, et, ey, hedeg, hslope⟩⟩ :=
    diagonal_plane_projection_model hn a x hb hs
      (genericSurfaceCoordinates_nonconstant (by omega) C) l ((hasPlaneRelation_iff C l).mp hplane)
  let f : Fin 3 → Fin 4 := ![r, i, j]
  have hfin : Function.Injective f := by
    intro s t h
    fin_cases s <;> fin_cases t <;> simp_all [f]
  have hf (m : Fin 3) : f m ≠ l := by
    fin_cases m
    · exact hrl
    · exact hil
    · exact hjl
  obtain ⟨hA, hB⟩ := coeff_ne_zero_of_jacobian hn (hJac qbar)
  let P : PlaneProjectionChart C l := ⟨⟨f, hfin⟩, hf, hj, Units.mk0 A hA, Units.mk0 B hB⟩
  have hratio : P.ratios = ![x r / x j, x i / x j, 1] := by
    ext m
    fin_cases m
    · rfl
    · rfl
    · exact div_self hj
  let φ : P.imageField →ₐ[qbar] C.C.functionField :=
    (IntermediateField.adjoin qbar _).val.comp e.toAlgHom
  let _ := φ.toRingHom.toAlgebra
  let _ := P.imageRing_isDomain (by omega : 0 < n)
  have hdeg : (Module.finrank P.imageField C.C.functionField : ℚ) =
      (signedCurveDegree C : ℚ) / n := hedeg
  have hh : 0 < (signedCurveDegree C : ℚ) := by
    exact_mod_cast signedCurveDegree_pos (by omega : 0 < n) C
  have hnp : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hfinrank : 0 < Module.finrank P.imageField C.C.functionField := by
    exact_mod_cast (hdeg ▸ div_pos hh hnp :
      0 < (Module.finrank P.imageField C.C.functionField : ℚ))
  refine ⟨⟨P, ?_⟩, hslope⟩
  refine ⟨?_, φ, et, ey, Module.finite_of_finrank_pos hfinrank, hdeg⟩
  rw [hratio]
  exact heq

/-- The “Function field inequality” gives canonical slope at least `(n-8)/3` for every
closed curve off the geometric diagonal lines, in any genus. In the plane cases the
projection to a smooth plane curve gives the stronger lower bound `n-3`. -/
theorem signedCurve_uniform_slope (hF : FullSpanCurveBounds.{0, 0}) (hn : 5 ≤ n)
    (C : Vojta.Curve (signedSurface n a))
    (hnondiagonal : ∀ D : DiagonalData n a, ¬ Set.range C.i ⊆ Set.range (diagonalLine D)) :
    0 < signedCurveDegree C ∧
    ((n : ℚ) - 8) / 3 ≤ (2 * (curveGenus (signedSurfaceToSpec n a) C : ℚ) - 2) /
      (signedCurveDegree C : ℚ) := by
  classical
  have hn₀ : 0 < n := by omega
  let _ := C.integral
  let _ := C.closed
  let _ := LogDet.fieldScalars (C.i ≫ signedSurfaceToSpec n a)
  let _ := isCurve_signedSurface hn₀ C
  let x := genericSurfaceCoordinates C.i
  obtain ⟨_, _, _, hs, htest, _⟩ := genericSurfaceCoordinates_spec C.i
  have hnc := genericSurfaceCoordinates_nonconstant hn₀ C
  have hpos := signedCurveDegree_pos hn₀ C
  refine ⟨hpos, ?_⟩
  have hplane (l : Fin 4) (h : x l = 0 ∨ ThreeTermRelation (K := qbar) n x l) :
      ((n : ℚ) - 8) / 3 ≤ (2 * (curveGenus (signedSurfaceToSpec n a) C : ℚ) - 2) /
        (signedCurveDegree C : ℚ) := by
    refine le_trans ?_ (curve_projection_genus (by omega) C l ((hasPlaneRelation_iff C l).mpr h)).2
    have hn' : (5 : ℚ) ≤ n := by exact_mod_cast hn
    linarith only [hn']
  let y := fun r ↦ algebraMap qbar C.C.functionField (a r : qbar) * x r ^ n
  let rank := Module.finrank qbar (Submodule.span qbar (Set.range y))
  have hrank : rank ≤ 3 := finrank_span_le_of_sum_eq_zero y hs
  by_cases hr : rank = 3
  · have hb := four_power_rank_three_bound hF hn₀ a x hs hr
    have hb' : ((n : ℚ) - 8) * (signedCurveDegree C : ℚ) ≤
        6 * ((curveGenus (signedSurfaceToSpec n a) C : ℚ) - 1) := by
      exact_mod_cast hb
    apply (le_div_iff₀ (Int.cast_pos.mpr hpos)).mpr
    linarith only [hb']
  have hr₂ : rank ≤ 2 := by omega
  rcases four_power_cases_of_rank_le_two hn₀ a x hs hnc hr₂ with ⟨l, hl⟩ | ⟨l, b, hb⟩ |
      ⟨_, p, h₁, h₂, _⟩
  · exact hplane l (Or.inl hl)
  · exact hplane l (Or.inr ⟨b, hb⟩)
  · obtain ⟨D, _, hD⟩ := (exists_diagonalLine_iff_paired_cancel hn₀ (Set.range C.i) x htest p).mpr
      ⟨h₁, h₂⟩
    exact (hnondiagonal D hD).elim

end AbcDConjecture.Remarks.Fermat
