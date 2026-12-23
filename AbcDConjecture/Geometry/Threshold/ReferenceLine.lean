/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Geometry.Threshold.ReferenceCharts
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Geometry.Threshold.ReferencePresentation
import AbcDConjecture.Vojta.Comparison.CartierLine
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Representation

/-! # The Cartier divisor line of the eliminated coordinate -/

open AbcDConjecture.Vojta AbcDConjecture.Vojta.Comparison

namespace AbcDConjecture.Threshold

/-- The reference equation cuts a reduced effective Cartier divisor with ample divisor line. -/
public theorem reference_line (k : Type) [Field k]
    (n : ℕ) (hn : 2 ≤ n) :
    let Z := referenceDivisor k n
    Vojta.IsEffectiveCartier Z ∧ (∃ H, Vojta.LineOf Z H) ∧
      ∀ H, Vojta.LineOf Z H → Vojta.Ample H := by
  have he := reference_effectiveCartier (k := k) (n := n) hn
  refine ⟨he, ⟨_, lineOf_cartier _ he⟩, ?_⟩
  intro H hH x
  obtain ⟨i, hi⟩ := exists_mem_referenceChart k n x
  obtain ⟨e⟩ : Represents (referenceO1 k n) (tensorPow H 1) := by
    simpa only [pow_one] using (reference_represents n k hn hH).pow 1
  obtain ⟨s, hs⟩ := lift_global e (referenceRawCoord_reg k n i)
  refine ⟨1, Nat.one_pos, s, referenceChart k n i, hi, fun y => ?_⟩
  rw [raw_generates e s y trivial, hs, referenceRawCoord_isUnit]

end AbcDConjecture.Threshold
