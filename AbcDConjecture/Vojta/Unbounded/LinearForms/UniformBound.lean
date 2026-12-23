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
public import AbcDConjecture.Transcendence.Arith.Gauge.NF
public import AbcDConjecture.Vojta.Unbounded.FieldTerms
public import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
public import AbcDConjecture.Vojta.Unbounded.LinearForms.LocalLoss
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # A linear forms estimate with effective control of the exceptional degree

`α` indexes coordinates within each basis, `β` indexes bases and `γ` indexes all form-values.
The estimate allows a different selection of basis at every place. Its degree bound is computable;
the heights of the exceptional equation and the error constant need not be effective.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms

open AbcDConjecture.Transcendence.Arith MvPolynomial
open Fintype (card)

/-- Coefficient of the projective height in the linear forms bound. -/
def factor (α γ : Type*) [Fintype α] [Fintype γ] (E : ℕ) : ℝ :=
  card α + 100 * (card α : ℝ) ^ 2 * card γ / E

/-- The linear forms estimate for unimodular changes of basis. `idx` selects the form-values in
one basis. Each `M b` takes basis-`b` coordinates to the reference basis. `deg` bounds the degree
as a function of the numbers of coordinates and bases, and the integer accuracy parameter `E`. -/
def UniformFormsBound (deg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β : Type)
    [Fintype α] [DecidableEq α] [Nontrivial α]
    [Fintype β] [DecidableEq β] [Nontrivial β],
  let d := deg (card α) (card β)
  Computable d ∧
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (idx : β → α → γ) (base : β) (M : β → (Matrix α α ℤ)ˣ)
    (E : ℕ), 10 * card α ≤ E →
  ∃ P : MvPolynomial α ℚ, P ≠ 0 ∧ P.IsHomogeneous (d E) ∧
  ∀ u : ℝ, 0 < u → ∃ C : ℝ,
  ∀ (K : Type) [Field K] [NumberField K] (a : γ → K),
    aeval (a ∘ idx base) P ≠ 0 → (∀ i, a i ≠ 0) →
    (∀ b, ((M b).val.map (Int.castRingHom K)).mulVec (a ∘ idx b) = a ∘ idx base) →
    ∀ sel : Place K → β,
      Gauge.mean (fun v => ∑ i, lam a v (idx (sel v) i)) ≤
        factor α γ E * projectiveHeight a + radical a + C * cost u K

end AbcDConjecture.Vojta.Unbounded.LinearForms
