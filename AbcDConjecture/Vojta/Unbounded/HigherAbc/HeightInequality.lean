/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
public import AbcDConjecture.Vojta.Unbounded.FieldTerms

/-!
# The sharp higher abc inequality
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Unbounded

/-- Field generated over `F` by all ratios of coordinates of `a`. -/
def ratioField (F : Type*) [Field F] {ι E : Type*} [Field E] [Algebra F E] (a : ι → E) :
    IntermediateField F E :=
  IntermediateField.adjoin F {x | ∃ i j, a i / a j = x}

/-- The sharp higher abc bound, off one homogeneous exceptional equation in each dimension.
For three terms (`n = 2`) the exceptional polynomial is `1`. -/
def SharpHigherAbc : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧ (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n + 1) → E),
          ∑ i, a i = 0 → (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (ratioField F a) ≤ b →
            tupleHeight a ≤ (1 + ε) * (radical a + charge F E) + C * cost u F

end AbcDConjecture.Vojta.Unbounded
