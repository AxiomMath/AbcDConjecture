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
import AbcDConjecture.Extended.Local.Sorted
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Defs
import Mathlib.Order.Monotone.Defs

/-! # Lemma 6.2: local weight comparisons -/

namespace AbcDConjecture.Extended

/-- Lemma 6.2: count the positive entries, with equality for binary orders;
positive integer scaling can only increase the weight. -/
public theorem weight_properties {n : ℕ}
    (d : Fin (n + 1) → ℕ) (h0 : ∃ i j, i ≠ j ∧ d i = 0 ∧ d j = 0) :
    let E := weight (fun i ↦ (d i : ℤ))
    (Finset.univ.filter (fun i ↦ 0 < d i)).card ≤ E ∧
      ((∀ i, d i ≤ 1) → E = (Finset.univ.filter (fun i ↦ 0 < d i)).card) ∧
      ∀ k : ℕ, 1 ≤ k → E ≤ weight (fun i ↦ (k : ℤ) * d i) := by
  dsimp only
  let s := d ∘ Tuple.sort d
  let pos (j : Fin n) (i : Fin (j.val + 1)) : Fin (n + 1) :=
    ⟨i.val + 1, Nat.succ_lt_succ ((Nat.le_of_lt_succ i.isLt).trans_lt j.isLt)⟩
  let candidate (f : ℕ → ℤ) (j : Fin n) (i : Fin (j.val + 1)) : ℕ :=
    (f (s j.succ) - f (s (pos j i))).toNat + i.val
  let row (f : ℕ → ℤ) (j : Fin n) : ℕ :=
    Finset.univ.inf' Finset.univ_nonempty (candidate f j)
  -- The same permutation gives an increasing rearrangement after a monotone map.
  have hweight (f : ℕ → ℤ) (hf : Monotone f) :
      weight (fun i ↦ f (d i)) = ∑ j : Fin n, row f j := by
    have hsort : (f ∘ d) ∘ Tuple.sort (f ∘ d) = f ∘ s :=
      ((Tuple.comp_sort_eq_comp_iff_monotone (f := f ∘ d) (σ := Tuple.sort d)).mpr
        (hf.comp (Tuple.monotone_sort d))).symm
    change weight (f ∘ d) = _
    unfold weight
    rw [hsort]
    rfl
  have hzeros : 1 < (Finset.univ.filter (fun i ↦ d i = 0)).card := by
    obtain ⟨a, b, hab, ha, hb⟩ := h0
    exact Finset.one_lt_card_iff.mpr ⟨a, b, by simp [ha], by simp [hb], hab⟩
  have hzero (j : Fin (n + 1)) (hj : j.val ≤ 1) : s j = 0 :=
    (sorted_eq_zero_iff d j).mpr (lt_of_le_of_lt hj hzeros)
  have hs0 : s 0 = 0 := hzero 0 (Nat.zero_le 1)
  let cast : ℕ → ℤ := fun a ↦ a
  have hbase := hweight cast Int.natCast_strictMono.monotone
  have hfirst (j : Fin n) (i : Fin (j.val + 1)) (hi : i.val = 0) :
      candidate cast j i = s j.succ := by
    have hz : s (pos j i) = 0 := hzero _ (by
      change i.val + 1 ≤ 1
      omega)
    simp [candidate, cast, hz, hi]
  let positive (j : Fin (n + 1)) : ℕ := if 0 < s j then 1 else 0
  have hcount : (Finset.univ.filter (fun i ↦ 0 < d i)).card =
      ∑ j : Fin n, positive j.succ := by
    calc
      _ = ∑ j : Fin (n + 1), (if 0 < d j then 1 else 0) := Finset.card_filter _ _
      _ = ∑ j : Fin (n + 1), positive j :=
        (Fintype.sum_equiv (Tuple.sort d) positive _ (fun _ ↦ rfl)).symm
      _ = _ := by simpa [positive, hs0] using Fin.sum_univ_succ positive
  have hlower (j : Fin n) : positive j.succ ≤ row cast j := by
    by_cases hj : 0 < s j.succ
    · change (if 0 < s j.succ then 1 else 0) ≤ _
      rw [ite_eq_left hj]
      apply Finset.le_inf'
      intro i _
      by_cases hi : i.val = 0
      · rw [hfirst j i hi]
        exact hj
      · dsimp only [candidate]
        omega
    · simpa only [positive, ite_eq_right hj] using Nat.zero_le (row cast j)
  have hlower_sum : (∑ j : Fin n, positive j.succ) ≤ ∑ j : Fin n, row cast j :=
    Finset.sum_le_sum (fun j _ ↦ hlower j)
  refine ⟨?_, ?_, ?_⟩
  · exact hcount.trans_le (hlower_sum.trans_eq hbase.symm)
  · intro hbinary
    rw [hbase, hcount]
    refine le_antisymm (Finset.sum_le_sum fun j _ ↦ ?_) hlower_sum
    calc
      row cast j ≤ candidate cast j 0 := Finset.inf'_le _ (Finset.mem_univ 0)
      _ = s j.succ := hfirst j 0 rfl
      _ ≤ positive j.succ := by
        have hj : s j.succ ≤ 1 := hbinary _
        dsimp only [positive]
        split <;> omega
  · intro k hk
    let scale : ℕ → ℤ := fun a ↦ (k : ℤ) * a
    have hscale : Monotone scale := fun a b hab ↦
      mul_le_mul_of_nonneg_left (Int.natCast_strictMono.monotone hab) (by omega)
    change weight (fun i ↦ cast (d i)) ≤ weight (fun i ↦ scale (d i))
    rw [hbase, hweight scale hscale]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.inf'_mono_fun
    intro i _
    have hij : pos j i ≤ j.succ := Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)
    have hsi : s (pos j i) ≤ s j.succ := Tuple.monotone_sort d hij
    have hdiff : 0 ≤ (s j.succ : ℤ) - (s (pos j i) : ℤ) := by omega
    have hk' : (1 : ℤ) ≤ k := by omega
    have hmul := mul_le_mul_of_nonneg_right hk' hdiff
    rw [one_mul, mul_sub] at hmul
    dsimp only [candidate, cast, scale]
    omega

end AbcDConjecture.Extended
