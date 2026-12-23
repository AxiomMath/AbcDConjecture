/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import AbcDConjecture.Geometry.Hyperplane
public import AbcDConjecture.Vojta.Statements
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.Geometry.Threshold.ExceptionalLocus
import AbcDConjecture.Geometry.Threshold.GeometricBounds
import AbcDConjecture.Geometry.Threshold.IntegralBound
import AbcDConjecture.Geometry.Threshold.ModelComparison
import AbcDConjecture.Vojta.HeightBoundOnOpen

/-! # Exceptional locus, geometric threshold and uniform bound for zero sums -/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial UniqueFactorizationMonoid
open scoped BigOperators

namespace AbcDConjecture

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Partial form of Theorem 4.1.
The exceptional set and both bounds for the threshold, followed by the integer inequality.
The hyperplane class is specified by its coordinate divisor, independently of the representative
module sheaf used for it. -/
theorem zeroSum_exceptionalLocus_threshold_and_radical_bound
    (n : ℕ) (hn : 2 ≤ n) :
    let A := homogeneousSubmodule (Fin n) ℚ
    let π := Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (A 0)))
    let D := coordinateBoundary ℚ n
    let Z : (Proj A).IdealSheafData := .vanishingIdeal
      ⟨ProjectiveSpectrum.zeroLocus A {zeroSumCoord ℚ n 0},
        ProjectiveSpectrum.isClosed_zeroLocus ..⟩
    Vojta.exceptionalLocus π D = D ∪ subsumLocus ℚ n ∧
      (∃ H, Vojta.LineOf Z H) ∧ (∀ H, Vojta.LineOf Z H →
        1 / (n.choose 2 : ℝ) ≤ Vojta.slopeThreshold π D H ∧
        Vojta.slopeThreshold π D H ≤ 1 / (2 * (n : ℝ) - 3)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : Fin (n + 1) → ℤ,
        IsPrimitiveRelation Finset.univ x → NoVanishingSubsum Finset.univ x →
        (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) ≤
          C * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ ((n.choose 2 : ℝ) + ε) := by
  obtain ⟨-, -, -, -, -, -, ⟨H, hH⟩, -⟩ := Threshold.model ℚ n hn
  refine ⟨(Threshold.exception ℚ n hn).2, ⟨H, hH⟩, Threshold.geometric_bounds ℚ n hn, ?_⟩
  intro ε hε
  obtain ⟨C, -, hbound⟩ := Threshold.integral_bound Vojta.height_bound_on_open n hn H hH
    (Threshold.geometric_bounds ℚ n hn H hH).1 ε hε
  exact ⟨C, hbound⟩

end AbcDConjecture
