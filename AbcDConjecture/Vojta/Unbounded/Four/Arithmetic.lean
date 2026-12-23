/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.FieldTerms
public import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical

/-! # Arithmetic conventions for the four-term inequality

Number fields are intermediate fields of the complex algebraic numbers over `ℚ`.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four

open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Transcendence.Arith (projectiveHeight)

/-- Logarithmic radical in `E` of a tuple defined over `E`, extended by zero to all tuples. -/
def rad (E : IntermediateField ℚ qbar) [NumberField E] {ι : Type*} (x : ι → qbar) : ℝ :=
  open Classical in
  if h : ∀ i, x i ∈ E then radical (fun i => (⟨x i, h i⟩ : E)) else 0

lemma rad_eq {E : IntermediateField ℚ qbar} [NumberField E] {ι : Type*} {x : ι → qbar}
    (h : ∀ i, x i ∈ E) : rad E x = radical (fun i => (⟨x i, h i⟩ : E)) :=
  dite_eq_left h

/-- The three-term inequality over subfields of the fixed algebraic closure. -/
def Triple : Prop :=
  ∀ c : ℝ, 1 < c → ∀ u : ℝ, 0 < u → ∃ C : ℝ,
    ∀ (E : IntermediateField ℚ qbar) [NumberField E] (x : Fin 3 → qbar),
      (∀ i, x i ∈ E) → (∀ i, x i ≠ 0) → ∑ i, x i = 0 →
        projectiveHeight x ≤ c * rad E x + C * cost u E

end AbcDConjecture.Vojta.Unbounded.Four
