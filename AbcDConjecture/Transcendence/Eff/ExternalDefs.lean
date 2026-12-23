/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! # Code formats for algorithms

The codes are products and lists of naturals and integers, and are primitively codable.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Transcendence.Effective

/-- A rational number code: an integer numerator and a natural denominator. -/
abbrev RatCode := ℤ × ℕ

/-- Decode a rational number code, treating a zero denominator as a code for zero. -/
def decodeRat (z : RatCode) : ℚ := z.1 / (z.2 : ℚ)

/-- A real algebraic number code: a list of rational coefficients in ascending degree order,
and two rational endpoints for an open interval isolating one root. -/
abbrev AlgCode := List RatCode × RatCode × RatCode

/-- A complex algebraic number code: separate real algebraic codes for the real and imaginary
parts. -/
abbrev ComplexCode := AlgCode × AlgCode

/-- Decode the coefficients of a rational polynomial, with the constant coefficient first. -/
def decodeCoeff (l : List RatCode) : Polynomial ℚ :=
  l.foldr (fun z p => Polynomial.C (decodeRat z) + Polynomial.X * p) 0

/-- A code describes `x` if `x` is a root in the code's open interval. -/
def AlgCode.describes (z : AlgCode) (x : ℝ) : Prop :=
  (decodeRat z.2.1 : ℝ) < x ∧ x < (decodeRat z.2.2 : ℝ) ∧
    Polynomial.aeval x (decodeCoeff z.1) = 0

/-- Decode the unique real algebraic root described by the code, or return zero if there is no
unique such root. -/
def decodeAlg (z : AlgCode) : algebraicClosure ℚ ℝ := by
  classical
  exact if h : ∃! x : algebraicClosure ℚ ℝ, z.describes x then h.exists.choose else 0

/-- Form a complex algebraic number from its real and imaginary parts. -/
def mkAlgComplex (x y : algebraicClosure ℚ ℝ) : qbar :=
  ⟨⟨x, y⟩, by
    have h (z : algebraicClosure ℚ ℝ) : ((z : ℝ) : ℂ) ∈ qbar :=
      mem_algebraicClosure_iff.mpr
        ((mem_algebraicClosure_iff.mp z.property).isIntegral.map Complex.ofRealAm).isAlgebraic
    rw [Complex.mk_eq_add_mul_I]
    exact qbar.add_mem (h x) (qbar.mul_mem (h y)
      (mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic))⟩

/-- Decode the real and imaginary parts of a complex algebraic number code. -/
def decodeComplex (z : ComplexCode) : qbar := mkAlgComplex (decodeAlg z.1) (decodeAlg z.2)

/-- A polynomial code is a list of terms. Each term gives a list of variable indices (repeated for
powers) and a coefficient code. A term with any out-of-range index decodes to zero. -/
abbrev PolyCode (α : Type) := List (List ℕ × α)

/-- Decode a polynomial by summing its terms, using `dec` to interpret the coefficients. -/
def decodePoly {α : Type} {R : Type*} [CommSemiring R] (dec : α → R) (n : ℕ)
    (l : PolyCode α) : MvPolynomial (Fin n) R :=
  (l.map fun p => MvPolynomial.C (dec p.2) *
    (p.1.map fun i => if h : i < n then MvPolynomial.X (⟨i, h⟩ : Fin n) else 0).prod).sum

end AbcDConjecture.Transcendence.Effective
