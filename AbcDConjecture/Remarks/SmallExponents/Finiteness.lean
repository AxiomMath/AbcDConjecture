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
public import AbcDConjecture.Geometry.Plane.Surface
public import AbcDConjecture.Remarks.Arithmetic.FourPowerBound
public import AbcDConjecture.Remarks.Fermat.Curves.DiagonalScheme
public import AbcDConjecture.Remarks.Fermat.Curves.FiniteFamily
public import AbcDConjecture.Remarks.Fermat.Curves.Generic
public import AbcDConjecture.Remarks.Fermat.Curves.Genus
public import AbcDConjecture.Remarks.Fermat.Threshold.Hyperplane
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Statements
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import AbcDConjecture.Remarks.CurveHeightBounds
import AbcDConjecture.Remarks.SmallExponents
import AbcDConjecture.Remarks.SmallExponents.Hypotheses

/-! # Finiteness and low-genus curves for signed four-power equations

Primitive nondegenerate solutions are jointly finite in the large-exponent range. In degrees
five through eight, finitely many low-genus curves cover the rational projective points on each
signed surface, up to finitely many exceptions. A rank and degree bound controls the geometric
low-genus curves, and the genus-zero curves in degree eight are exactly the diagonal lines.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial
open AbcDConjecture.Plane
open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Vojta

namespace AbcDConjecture.Remarks

open Fermat

/-- The conclusions of Remark 8.3, with the formal premises discharged.
Primitive nondegenerate four-power solutions are jointly finite for exponents at least
thirteen, and hence for exponents at least fourteen. In degrees five through eight, all but
finitely many rational projective points on each signed surface lie on a finite family of
geometric curves of genus at most one. In every degree at least five, a geometric low-genus curve
is diagonal or has signed-power rank three and positive hyperplane degree `h` satisfying
`(n - 8) * h ≤ 6 * (g - 1)` on every resolution, where `g` is the genus. In degree eight the
genus-zero curves are exactly the diagonal lines. -/
public theorem fourPowers_in_exponent_ranges_unconditional :
    ((fourTermSignedPowerSolutions 13).Finite ∧ (fourTermSignedPowerSolutions 14).Finite) ∧
    (∀ (n : ℕ), 5 ≤ n → n ≤ 8 → ∀ ε : Fin 4 → ℤˣ,
      let a := fun i ↦ Units.map (Int.castRingHom ℚ).toMonoidHom (ε i)
      let b := fun i ↦ Units.map (algebraMap ℚ qbar).toMonoidHom (a i)
      let π := signedSurfaceToSpec n a
      let ρ := signedSurfaceToSpec n b
      ∃ (g : signedSurface n b ⟶ signedSurface n a)
        (sq : IsPullback g ρ π (Spec.algebraMap ℚ qbar)) (e : Pt π ℚ ≃ RationalFermatPoint n ε)
        (N : ℕ) (C : Fin N → Curve (signedSurface n b)),
        (∀ j, curveGenus ρ (C j) ≤ 1) ∧
        (∀ (P : Pt π ℚ) (v : Fin 4 → ℚ) (hv : v ≠ 0),
          Projectivization.mk ℚ v hv = (e P).val →
          ∀ (f : MvPolynomial (Fin 4) ℚ) (d : ℕ), f.IsHomogeneous d →
            (Set.range P.val ⊆ surfaceZeroLocus n a f ↔ aeval v f = 0)) ∧
        {p : RationalFermatPoint n ε |
          geometricRationalPoint sq (e.symm p) ∉ ⋃ j, Set.range (C j).i}.Finite) ∧
    ((∀ (n : ℕ), 5 ≤ n → ∀ (a : Fin 4 → qbarˣ) (C : Curve (signedSurface n a)),
      let ρ := signedSurfaceToSpec n a
      let g := curveGenus ρ C
      g ≤ 1 →
      letI := C.integral
      letI := C.closed
      letI := LogDet.fieldScalars (C.i ≫ ρ)
      let x := genericSurfaceCoordinates C.i
      (∃ D : DiagonalData n a, Set.range C.i = Set.range (diagonalLine D)) ∨
        (Module.finrank qbar (Submodule.span qbar (Set.range fun i ↦
          algebraMap qbar C.C.functionField (a i : qbar) * x i ^ n)) = 3 ∧
         ∀ {V : Scheme.{0}} (f : V ⟶ C.C), Resolution (C.i ≫ ρ) ∅ f →
           let h := degree ((Scheme.Modules.pullback (f ≫ C.i)).obj (hyperplane n a))
           0 < h ∧ ((n : ℤ) - 8) * h ≤ 6 * ((g : ℤ) - 1))) ∧
      (∀ (a : Fin 4 → qbarˣ) (C : Curve (signedSurface 8 a)),
        curveGenus (signedSurfaceToSpec 8 a) C = 0 ↔
          ∃ D : DiagonalData 8 a, Set.range C.i = Set.range (diagonalLine D))) := by
  exact ⟨fourPowers_in_exponent_ranges.1 fourTermAbcd,
    fourPowers_in_exponent_ranges.2.1 strongBombieriLangWithClosedExceptionalLocus,
    fourPowers_in_exponent_ranges.2.2 fullSpanCurveBounds⟩

end AbcDConjecture.Remarks
