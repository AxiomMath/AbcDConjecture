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
public import AbcDConjecture.Transcendence.Eff.ExternalDefs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.Partrec

/-! # Encoding the computable exceptional set

The input and output are encoded as lists and products of integers and naturals.
-/

@[expose] public section

namespace AbcDConjecture.Vojta.Unbounded.Four

open AbcDConjecture.Transcendence AbcDConjecture.Transcendence.Effective

/-- For each rational input `c > 1`, a computable function lists the exceptional-curve equations
in `bad c` without duplicates and gives a rational polynomial for their union (their product).
The equations are in two variables, with the first coordinate nonzero on the open part of the
plane. The codes use only in-range variable indices, and each real or imaginary part of a complex
coefficient is specified by a unique root in an isolating interval. -/
def CanCompute {K : Type} [Field K] [Algebra ℚ K] (toQbar : K ≃ₐ[ℚ] qbar)
    (bad : ℝ → Set (MvPolynomial (Fin 2) K)) : Prop :=
  ∃ f : RatCode → PolyCode RatCode × List (PolyCode ComplexCode),
    Computable f ∧
    ∀ c, 1 < decodeRat c →
      let q := decodePoly decodeRat 2 (f c).1
      let ps := (f c).2.map (decodePoly (toQbar.symm ∘ decodeComplex) 2)
      MvPolynomial.map (algebraMap ℚ K) q = ps.prod ∧
      (∀ p, p ∈ ps ↔ p ∈ bad (decodeRat c)) ∧ ps.Nodup ∧
      (∀ t ∈ (f c).1, ∀ i ∈ t.1, i < 2) ∧
      (∀ l ∈ (f c).2, ∀ t ∈ l,
        ((∀ y, t.2.1.describes y ↔ y = (decodeAlg t.2.1 : ℝ)) ∧
         (∀ y, t.2.2.describes y ↔ y = (decodeAlg t.2.2 : ℝ))) ∧
        ∀ i ∈ t.1, i < 2)

end AbcDConjecture.Vojta.Unbounded.Four
