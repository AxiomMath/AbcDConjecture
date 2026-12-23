/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Extended.Weights
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Defs
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Fin

/-! # Truncated total order in the curve calculation of Theorem 7.1 -/

namespace AbcDConjecture.Extended

/-- Total normalized order truncated at `n - 1` is bounded by the exact weight, as used in the
curve argument in the proof of Theorem 7.1. -/
public theorem min_sum_le_weight {n : ℕ}
    (hn : 1 ≤ n) (d : Fin (n + 1) → ℕ) (h0 : ∃ i j, i ≠ j ∧ d i = 0 ∧ d j = 0) :
    min (n - 1) (∑ j, d j) ≤ weight (fun j ↦ (d j : ℤ)) := by
  let e := Tuple.sort (fun j ↦ (d j : ℤ))
  let s : Fin (n + 1) → ℕ := d ∘ e
  have hmono : Monotone s := by
    intro a b hab
    have h := Tuple.monotone_sort (fun j ↦ (d j : ℤ)) hab
    exact Int.ofNat_le.mp h
  obtain ⟨z, hz0, hsz⟩ : ∃ z : Fin (n + 1), z ≠ 0 ∧ s z = 0 := by
    obtain ⟨i, j, hij, hi, hj⟩ := h0
    by_cases he : e.symm i = 0
    · refine ⟨e.symm j, ?_, by simpa [s] using hj⟩
      intro hj0
      exact hij (e.symm.injective (he.trans hj0.symm))
    · exact ⟨e.symm i, he, by simpa [s] using hi⟩
  have hs0 : s 0 = 0 := by
    have h := hmono (show (0 : Fin (n + 1)) ≤ z from Nat.zero_le _)
    omega
  have htotal : (∑ j, d j) = ∑ j : Fin n, s j.succ := by
    rw [← Equiv.sum_comp e d]
    change (∑ j, s j) = _
    rw [Fin.sum_univ_succ, hs0, zero_add]
  let w (j : Fin n) : ℕ :=
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (j.val + 1) ↦
      ((s j.succ : ℤ) - (s ⟨i.val + 1, by omega⟩ : ℤ)).toNat + i.val)
  change min (n - 1) (∑ j, d j) ≤ ∑ j, w j
  rw [htotal]
  let P := Finset.univ.filter (fun j : Fin n ↦ 0 < s j.succ)
  by_cases hP : P.Nonempty
  · -- Index `l` of the first positive entry in the tail indexed by `Fin n`.
    let l := P.min' hP
    have hl : IsLeast (↑P : Set (Fin n)) l := P.isLeast_min' hP
    have hlpos : 0 < s l.succ := (Finset.mem_filter_univ l).mp hl.1
    have hz (j : Fin n) (hj : j < l) : s j.succ = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hjpos
      exact (not_le_of_gt hj) (hl.2 ((Finset.mem_filter_univ j).mpr hjpos))
    have hlval : 0 < l.val := by
      by_contra h
      have hzpos : 0 < z.val := Fin.val_pos_iff.mpr (Fin.pos_of_ne_zero hz0)
      have hle : l.succ ≤ z := by
        change l.val + 1 ≤ z.val
        omega
      have := hmono hle
      omega
    -- Candidates from zero entries pay the full order; the others pay at least `l.val`.
    have hw (j : Fin n) : min (s j.succ) l.val ≤ w j := by
      apply Finset.le_inf' _ _
      intro i _
      let a : Fin n := ⟨i.val, by omega⟩
      change min (s j.succ) l.val ≤ ((s j.succ : ℤ) - (s a.succ : ℤ)).toNat + i.val
      by_cases ha : a < l
      · simp [hz a ha]
      · have hli : l.val ≤ i.val := Nat.le_of_not_gt ha
        exact (min_le_right _ _).trans (hli.trans (Nat.le_add_left _ _))
    by_cases hlarge : ∃ j : Fin n, l.val < s j.succ
    · obtain ⟨j, hj⟩ := hlarge
      have hjmem : j ∈ Finset.Ici l := by
        apply Finset.mem_Ici.mpr
        exact le_of_not_gt fun h ↦ by simp [hz j h] at hj
      have hwj : l.val ≤ w j := by simpa [min_eq_right hj.le] using hw j
      have hrest : ((Finset.Ici l).erase j).card ≤ ∑ k ∈ (Finset.Ici l).erase j, w k := by
        rw [Finset.card_eq_sum_ones]
        apply Finset.sum_le_sum
        intro k hk
        have hlk : l ≤ k := Finset.mem_Ici.mp (Finset.mem_of_mem_erase hk)
        have hsk := hlpos.trans_le (hmono (Fin.succ_le_succ_iff.mpr hlk))
        exact (le_min hsk hlval).trans (hw k)
      refine (min_le_left _ _).trans ?_
      calc
        n - 1 ≤ ((Finset.Ici l).erase j).card + l.val := by
          rw [Finset.card_erase_of_mem hjmem, Fin.card_Ici]
          omega
        _ ≤ (∑ k ∈ (Finset.Ici l).erase j, w k) + w j := Nat.add_le_add hrest hwj
        _ = ∑ k ∈ Finset.Ici l, w k := Finset.sum_erase_add _ _ hjmem
        _ ≤ ∑ k, w k := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · simp only [not_exists, not_lt] at hlarge
      refine (min_le_right _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      simpa [min_eq_left (hlarge j)] using hw j
  · have hz (j : Fin n) : s j.succ = 0 := by
      exact Nat.eq_zero_of_not_pos fun hj ↦ hP ⟨j, (Finset.mem_filter_univ j).mpr hj⟩
    simp [hz]

end AbcDConjecture.Extended
