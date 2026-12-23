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
import AbcDConjecture.Vojta.Unbounded.RadicalExtension

/-! # Radical under extension -/

public section

namespace AbcDConjecture.Vojta.Unbounded.Four

open AbcDConjecture.Transcendence (qbar)

/-- Passing to a larger number field can only decrease the normalized radical of
a tuple defined over the smaller field. -/
lemma rad_anti {ι : Type*} [Finite ι] {E F : IntermediateField ℚ qbar} [NumberField E]
    [NumberField F] (hle : E ≤ F) {x : ι → qbar} (hmem : ∀ i, x i ∈ E) (hx : ∀ i, x i ≠ 0) :
    rad F x ≤ rad E x := by
  rw [rad_eq (fun i => hle (hmem i)), rad_eq hmem]
  apply radical_map_le (IntermediateField.inclusion hle).toRingHom
    (a := fun i => ⟨x i, hmem i⟩)
  intro i hi
  exact hx i (congrArg Subtype.val hi)

end AbcDConjecture.Vojta.Unbounded.Four
