/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import AbcDConjecture.Transcendence.Arith.Gauge.NF

/-!
# Jacobian bound for integral values of rational charts

Clearing the common denominator of a rational chart gives a polynomial Jacobian determinant.
`IntegerJacobianBound` formulates the height estimate on these determinants for a family of charts
with a separate chart chosen at each place of ℚ.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Geometry.Jacobian
open AbcDConjecture.Transcendence.Arith

/-- The formal Jacobian determinant of the chart `N/Z`, with the common denominator `Z²` cleared in
each row. -/
def clearedJacobian {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (Z : MvPolynomial I R) (N : I → MvPolynomial I R) : MvPolynomial I R :=
  Matrix.det (Matrix.of fun i j =>
    Z * MvPolynomial.pderiv j (N i) - N i * MvPolynomial.pderiv j Z)

/-- Given finitely many rational charts Nₐ/Z in the same variables x.
At integer tuples x giving also integer values y for every chart,
choose a chart at each place. The sum of log sizes of (cleared) Jacobian determinants
is at most the sum of log sizes of the outputs chosen at ∞,
up to arbitrarily small error relative to the scale H and proper closed exception.

The product formula cancels the common factors of `Z` in the Jacobian comparison. The resulting
logarithmic estimate uses `dy` at finite places and `dlog y` at infinity. -/
def IntegerJacobianBound : Prop :=
  ∀ (I A : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype A] [DecidableEq A] [Nontrivial A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ),
    Z ≠ 0 → (∀ a i, N a i ≠ 0) → (∀ a, clearedJacobian Z (N a) ≠ 0) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (P : MvPolynomial I ℤ) (H₀ : ℝ), P ≠ 0 ∧
    ∀ (x : I → ℤ) (y : A → I → ℤ),
      MvPolynomial.eval x P ≠ 0 →
      (∀ i, x i ≠ 0) →
      (∀ a i, y a i ≠ 0) →
      MvPolynomial.eval x Z ≠ 0 →
      (∀ a, MvPolynomial.eval x (clearedJacobian Z (N a)) ≠ 0) →
      (∀ a i, MvPolynomial.eval x (N a i) = MvPolynomial.eval x Z * y a i) →
      ∀ H : ℝ, H₀ ≤ H →
      (∀ i, |(x i : ℝ)| ≤ Real.exp H) →
      (∀ a i, |(y a i : ℝ)| ≤ Real.exp H) →
      ∀ c : Place ℚ → A,
      Gauge.mean (fun v : Place ℚ =>
        Real.log (v.abv (MvPolynomial.eval x (clearedJacobian Z (N (c v))))) -
        Gauge.arch v (∑ i, Real.log |(y (c v) i : ℝ)|)) ≤ ε * H

end AbcDConjecture.Vojta.Geometry.Jacobian
