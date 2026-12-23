/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Switch.GeneratedExpressions
public import AbcDConjecture.Vojta.Geometry.LogDifferential.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Valuative domination of rational charts

For each valuation, a generated expression dominates the logarithmic Jacobians of a finite menu of
rational charts. The comparison is strict when the chart coordinates are units but a prescribed
test is a nonunit.

Informal reading: work in a field `K` of characteristic zero with a tuple
`x` algebraically independent over ℚ and a volume functional `ℓ` on
differentials, normalized so `dx` has volume one. Given a valuation
(trivial on ℚ) and a finite set `S` of tests in ℚ(`x`), there is a generated
expression `j` dominating all logarithmic Jacobians (`ℓ` applied to the
tuple of logarithmic differentials) of tuples `f` of elements of `S`.
The comparison is by the multiplicative valuation. And it is strict if
every entry of `f` is a unit but some nonzero test is not.
-/

@[expose] public section

namespace AbcDConjecture.Vojta.Unbounded.Switch

open KaehlerDifferential AbcDConjecture.Vojta.Geometry

/-- At each valuation trivial on the rationals, one generated expression dominates all chart
Jacobians, strictly when the chart entries are units but some nonzero test is not. -/
def ValuativeDominationCriterion : Prop :=
  ∀ {K I : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    (O : ValuationSubring K) (_ : ∀ q, algebraMap ℚ K q ∈ O)
    (x : I → K) (ℓ : Ω[K⁄ℚ] [⋀^I]→ₗ[K] K) (_ : ℓ (D ℚ K ∘ x) = 1)
    (S : Finset K) (_ : ∀ t ∈ S, t ∈ IntermediateField.adjoin ℚ (Set.range x)),
    ∃ (j : K) (l : Multiset ℕ), Generated x j l ∧
      ∀ f : I → K, (∀ i, f i ∈ S) →
        O.valuation (ℓ (dlog ℚ ∘ f)) ≤ O.valuation j ∧
        ((∀ i, O.valuation (f i) = 1) → (∃ t ∈ S, t ≠ 0 ∧ O.valuation t ≠ 1) →
          O.valuation (ℓ (dlog ℚ ∘ f)) < O.valuation j)

end AbcDConjecture.Vojta.Unbounded.Switch
