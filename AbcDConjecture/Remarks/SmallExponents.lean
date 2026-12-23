/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Remarks.Arithmetic.FourPowerBound
public import AbcDConjecture.Remarks.Fermat.Curves.FiniteFamily
public import AbcDConjecture.Remarks.Fermat.Curves.SmallGenus
public import AbcDConjecture.Remarks.Fermat.Threshold.Hyperplane
import AbcDConjecture.Remarks.Fermat.Threshold.GenericDegree
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # The four-power equation in the small and large exponent ranges

The four-term radical bound gives a cutoff for integral powers. Input E gives a finite
cover of the rational points up to finitely many exceptions, and the
“Function field inequality” gives a genus–degree bound for low-genus curves. At degree eight
the rank-three inequality permits genus one; at degrees five through seven it permits either
genus zero or genus one.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial
open AbcDConjecture.Plane
open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Vojta
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Remarks

open Fermat

/-- The conclusions of Remark 8.3, separated by premise.
The four-term radical bound gives joint finiteness above the large-exponent cutoff. Input E
covers almost all rational projective solutions by finitely many low-genus curves. The
“Function field inequality” gives the rank and genus–degree bounds and identifies the rational
curves at degree eight as the diagonal lines. -/
public theorem fourPowers_in_exponent_ranges :
    (FourTermAbcd → (fourTermSignedPowerSolutions 13).Finite ∧
      (fourTermSignedPowerSolutions 14).Finite) ∧
    (StrongBombieriLangWithClosedExceptionalLocus → ∀ (n : ℕ), 5 ≤ n → n ≤ 8 → ∀ ε : Fin 4 → ℤˣ,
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
    (FullSpanCurveBounds.{0, 0} →
      (∀ (n : ℕ), 5 ≤ n → ∀ (a : Fin 4 → qbarˣ) (C : Curve (signedSurface n a)),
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
  refine ⟨finite_fourPowers_of_fourTermRadicalBound, ?_, ?_⟩
  · intro hE n hn _ ε
    obtain ⟨g, sq, e, N, C, hC, _, he, hf⟩ := finite_exceptional_projective_curve_family hE n hn ε
    exact ⟨g, sq, e, N, C, fun j ↦ (hC j).1, he, hf⟩
  · intro hF
    refine ⟨?_, fun _ C ↦ genus_zero_iff_diagonal_degree_eight hF C⟩
    intro n hn a C ρ g hg
    let _ := C.integral
    let _ := C.closed
    let _ := LogDet.fieldScalars (C.i ≫ ρ)
    rcases low_genus_curve_alternatives hF hn C hg with h | ⟨hr, hh⟩
    · exact Or.inl h
    refine Or.inr ⟨hr, fun f hf ↦ ?_⟩
    obtain ⟨j, hj, hgen, _, _, ev, hev, hpt⟩ := genericSurfaceCoordinates_spec C.i
    obtain ⟨he, hp⟩ := degree_of_generic_chart (by omega : 0 < n) C.i C.dim f hf j
      (genericSurfaceCoordinates C.i) hj hgen ev hev hpt
    exact ⟨hp, he ▸ hh⟩

end AbcDConjecture.Remarks
