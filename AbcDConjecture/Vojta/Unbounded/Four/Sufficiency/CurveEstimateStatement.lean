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
public import AbcDConjecture.Vojta.Unbounded.FieldTerms
public import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Data.Set.Card
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor

/-!
# Four terms on a non-exceptional curve

`Sufficiency` is the height bound on a curve whose geometric genus is at least two, or for which
`c * (2 * g - 2 + r)` strictly exceeds the degree. The coordinate ratios generate the function
field and their values must lie in `E`; the field `E` need not contain a fixed field of definition
of the curve. Poles and zeros of coordinates are absorbed in the additive constant.
-/

namespace AbcDConjecture.Vojta.Unbounded.Four

open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Transcendence.Arith (projectiveHeight)

/-- Height estimate for a generating four-tuple outside the exceptional numerical range. -/
@[expose] public def Sufficiency : Prop :=
  ∀ (F : Type) [Field F] [Algebra qbar F] [IsCurve qbar F]
    (x : Fin 4 → F), (∀ i, x i ≠ 0) →
    IntermediateField.adjoin qbar (Set.range x) = ⊤ →
    ∀ c : ℝ, 0 < c →
    (2 ≤ genus qbar F ∨
     (deg (lineDiv qbar x) : ℝ) < c * (2 * (genus qbar F : ℝ) - 2 + (marks qbar x).ncard)) →
    ∀ u : ℝ, 0 < u → ∃ C : ℝ,
      ∀ (P : Place qbar F) (E : IntermediateField ℚ qbar) [NumberField E],
        (∀ i, P.res (x i) ∈ E) →
        projectiveHeight (P.res ∘ x) ≤ c * rad E (P.res ∘ x) + C * cost u E

end AbcDConjecture.Vojta.Unbounded.Four
