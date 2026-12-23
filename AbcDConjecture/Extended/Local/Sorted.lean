/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card

/-! # The initial segment of zero orders for the weight comparisons of Lemma 6.2 -/

namespace AbcDConjecture.Extended

/-- In the ordering used for Lemma 6.2, zero valuations occupy precisely the first `#zeros`
positions. -/
public theorem sorted_eq_zero_iff {m : ℕ}
    (d : Fin m → ℕ) (j : Fin m) : d (Tuple.sort d j) = 0 ↔
      j.val < (Finset.univ.filter (fun i ↦ d i = 0)).card := by
  have hcard : (Finset.univ.filter (fun i ↦ d (Tuple.sort d i) = 0)).card =
      (Finset.univ.filter (fun i ↦ d i = 0)).card := by
    apply Finset.card_equiv (Tuple.sort d)
    simp
  rw [← hcard]
  simpa only [Function.comp_apply, Nat.le_zero] using
    (Tuple.lt_card_le_iff_apply_le_of_monotone (j := j) (a := 0) (Tuple.monotone_sort d)).symm

end AbcDConjecture.Extended
