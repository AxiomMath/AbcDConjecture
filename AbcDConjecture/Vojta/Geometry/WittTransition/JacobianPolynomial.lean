/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Witt.Defs
public import AbcDConjecture.ABC.Witt.Vec
public import AbcDConjecture.ABC.Witt.Weight
public import AbcDConjecture.Vojta.Geometry.Jacobian.IntegerCriterion
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Rational chart certificates

A chart representative expresses a Witt polynomial in the new coordinates,
with a cleared Jacobian factor and bounds on the weighted degrees.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Geometry.Jacobian
open AbcDConjecture.ABC.Witt

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Existence of the chart representative. `Z` is a denominator, `N` the numerator tuple. -/
def ChartRep (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)
    (δ : ℝ) (D : ℕ) {m p : ℕ} [Fact p.Prime]
    (F : WP I (m + 1) (ZMod p)) : Prop :=
  ∃ f : WP (I ⊕ I) (m + 1) (ZMod p),
    (∀ i j, (Sum.inl i, j) ∈ f.vars → j = 0) ∧
    Deg (scaledWt p (Sum.elim (fun _ => 1) (fun _ => 0))) (δ * D) f ∧
    (∀ i, Deg (scaledWt p (fun j => if j = Sum.inr i then 1 else 0)) ((1 + δ) * D) f) ∧
    ∀ (R : Type) [CommRing R] [CharP R p] [Algebra (ZMod p) R]
      (x y : I → W p (m + 1) R),
      IsUnit (W.base (MvPolynomial.aeval x Z)) →
      (∀ i, MvPolynomial.aeval x (N i) = MvPolynomial.aeval x Z * y i) →
      (W.base (MvPolynomial.aeval x Z)) ^ (2 * Fintype.card I * D) *
        waeval (Sum.elim x y) f =
      (W.base (MvPolynomial.aeval x (clearedJacobian Z N))) ^ D *
        waeval x F

/-- Existence with all the requested chart representatives, in length m+1 at scale D. -/
def HasChartPoly {A : Type} (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ)
    (δ : ℝ) (m D p : ℕ) [Fact p.Prime] : Prop :=
  ∃ F : WP I (m + 1) (ZMod p), F ≠ 0 ∧ Deg (wt p) (((Fintype.card I : ℝ) + 1) * D) F ∧
    ∀ a, ChartRep Z (N a) δ D F

/-- For arbitrarily large `m` and sufficiently large primes, `D` can be any positive multiple of
the fixed factor `T₀` times `p ^ m`. -/
def RationalCertificate : Prop :=
  ∀ (I A : Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ),
    Z ≠ 0 → (∀ a, clearedJacobian Z (N a) ≠ 0) →
    ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ m ≥ M, ∃ T₀ : ℕ, 0 < T₀ ∧
      ∀ T : ℕ, T₀ ∣ T → 0 < T →
      ∀ᶠ p : ℕ in Filter.atTop, ∀ _ : Fact p.Prime, HasChartPoly Z N δ m (T * p ^ m) p

end AbcDConjecture.Vojta.Geometry.Jacobian
