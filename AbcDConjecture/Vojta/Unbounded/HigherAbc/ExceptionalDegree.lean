/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.FieldTerms
public import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
public import Mathlib.Computability.Partrec
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Computable exceptional degree in the absolute case
-/

@[expose] public section

namespace AbcDConjecture.Vojta.Unbounded

/-- Absolute higher abc with a computable bound on the degree of an admissible exceptional
polynomial. -/
def ComputableExceptionalDegree (n : ℕ) (D : ℕ → ℕ) : Prop :=
  Computable D ∧
    ∀ N : ℕ, 1 ≤ N →
      ∃ P : MvPolynomial (Fin n) ℚ, P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧
        P.totalDegree ≤ D N ∧
        ∀ u : ℝ, 0 < u →
          ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E]
            (a : Fin (n + 1) → E),
            ∑ i, a i = 0 →
            (∀ i, a i ≠ 0) →
            MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
              tupleHeight a ≤ (1 + 1 / (N : ℝ)) * radical a + C * cost u E

/-- Absolute abc for triples, without an exceptional polynomial. -/
def AbsoluteTriple : Prop :=
  ∀ c : ℝ, 1 < c → ∀ u : ℝ, 0 < u →
    ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E] (a : Fin 3 → E),
      ∑ i, a i = 0 →
      (∀ i, a i ≠ 0) →
        tupleHeight a ≤ c * radical a + C * cost u E

end AbcDConjecture.Vojta.Unbounded
