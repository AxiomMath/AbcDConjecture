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
public import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
public import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
import AbcDConjecture.Vojta.Unbounded.RadicalProperties
import AbcDConjecture.Transcendence.Arith.AlgHeight.Basic

/-! # Field of evaluation -/

public section

namespace AbcDConjecture.Vojta.Unbounded.Four

open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Transcendence.Arith (projectiveHeight)

variable {ι : Type*}

/-- On coordinates in `E`, the absolute projective height equals the normalized tuple height. -/
lemma projectiveHeight_eq_tupleHeight {E : IntermediateField ℚ qbar} [NumberField E] [Finite ι]
    {x : ι → qbar} (h : ∀ i, x i ∈ E) :
    projectiveHeight x = tupleHeight (fun i => (⟨x i, h i⟩ : E)) := by
  rw [tupleHeight_eq]
  exact AbcDConjecture.Transcendence.Arith.projectiveHeight_map E.val (fun i => ⟨x i, h i⟩)

/-- The radical in a fixed field is nonnegative, including its default value off that field. -/
lemma rad_nonneg (E : IntermediateField ℚ qbar) [NumberField E] (x : ι → qbar) : 0 ≤ rad E x := by
  unfold rad
  split
  · exact radical_nonneg _
  · exact le_refl _

end AbcDConjecture.Vojta.Unbounded.Four
