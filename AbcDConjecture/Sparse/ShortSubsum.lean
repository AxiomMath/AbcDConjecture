/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

/-! # Proper partial sums in zero sums of at most three terms -/

namespace AbcDConjecture.Sparse

/-- Short-sum test for Remarks 1 and 3: no proper nonempty subsum of such a triple vanishes. -/
public theorem subsum_ne_zero_of_card_le_three
    {ι A : Type*} [AddCommMonoid A] {E : Finset ι} {t : ι → A} (hE : E.card ≤ 3)
    (hs : ∑ e ∈ E, t e = 0) (ht : ∀ e ∈ E, t e ≠ 0)
    {I : Finset ι} (hi : I.Nonempty) (hI : I ⊂ E) : ∑ e ∈ I, t e ≠ 0 := by
  classical
  have singleton_ne (J : Finset ι) (hJ : J ⊆ E) (hc : J.card = 1) : ∑ e ∈ J, t e ≠ 0 := by
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc
    simpa using ht e (hJ (Finset.mem_singleton_self e))
  by_cases h : I.card = 1
  · exact singleton_ne I hI.subset h
  have hc : (E \ I).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hI.subset
    have := Finset.card_lt_card hI
    have := hi.card_pos
    omega
  intro hz
  have htotal := Finset.sum_sdiff (f := t) hI.subset
  rw [hz, add_zero, hs] at htotal
  exact singleton_ne _ Finset.sdiff_subset hc htotal

end AbcDConjecture.Sparse
