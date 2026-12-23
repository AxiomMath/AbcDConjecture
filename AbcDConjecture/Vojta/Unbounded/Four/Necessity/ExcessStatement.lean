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
public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
public import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Data.Set.Card

/-!
# Numerical conditions for an unbounded height excess

For each of the two exceptional numerical conditions on a curve, the height excess over `c` times
the radical is unbounded over a fixed number field, even after excluding any finite set of points.
-/

@[expose] public section

namespace AbcDConjecture.Vojta.Unbounded.Four

open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Transcendence.Arith (projectiveHeight)

open Filter

/-- Unbounded excess away from finitely many places in the two exceptional cases. -/
def Necessity : Prop :=
  ∀ (F : Type) [Field F] [Algebra qbar F] [IsCurve qbar F] (x : Fin 4 → F),
    (∀ i, x i ≠ 0) →
    0 < deg (lineDiv qbar x) →
    ∀ c : ℝ, 1 < c → genus qbar F ≤ 1 →
      c * (2 * genus qbar F - 2 + (marks qbar x).ncard : ℝ) ≤ deg (lineDiv qbar x) →
      ∃ (E : IntermediateField ℚ qbar) (_ : NumberField E), ∀ C : ℝ,
        ∃ᶠ P : Place qbar F in cofinite, (∀ i, P.res (x i) ∈ E) ∧
          c * rad E (P.res ∘ x) + C < projectiveHeight (P.res ∘ x)

end AbcDConjecture.Vojta.Unbounded.Four
