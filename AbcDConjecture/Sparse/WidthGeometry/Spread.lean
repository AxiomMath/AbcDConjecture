/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.Newton

/-! # Vanishing integer weight spread -/

namespace AbcDConjecture.Sparse

/-- The spread of a finite set of integer values vanishes exactly for a constant family. -/
public theorem weightSpread_eq_zero_iff {α : Type*}
    (E : Finset α) (s : α → ℤ) : weightSpread E s = 0 ↔ ∃ c, ∀ e ∈ E, s e = c := by
  simp only [weightSpread, Finset.sup_eq_zero, Int.toNat_eq_zero, sub_nonpos]
  constructor
  · intro h
    obtain hE | ⟨a, ha⟩ := E.eq_empty_or_nonempty
    · exact ⟨0, by simp [hE]⟩
    · exact ⟨s a, fun e he ↦ le_antisymm (h e he a ha) (h a ha e he)⟩
  · rintro ⟨c, hc⟩ e he a ha
    simp [hc e he, hc a ha]

end AbcDConjecture.Sparse
