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
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Init

/-! # Strictly increasing order majorants for Proposition 6.1 -/

public section

namespace AbcDConjecture.Extended.Granville

private theorem strictMono_fin_int_gap {n : ℕ} {b : Fin n → ℤ} (hb : StrictMono b)
    {i j : Fin n} (hij : i ≤ j) : b i + (j.val : ℤ) - (i.val : ℤ) ≤ b j := by
  have h (k : ℕ) (hik : i.val ≤ k) : ∀ hk : k < n,
      b i + (k : ℤ) - (i.val : ℤ) ≤ b ⟨k, hk⟩ := by
    induction k, hik using Nat.le_induction with
    | base =>
      intro hi
      change b i + (i.val : ℤ) - (i.val : ℤ) ≤ b i
      omega
    | succ k hik ih =>
      intro hk
      have hk' : k < n := by omega
      have hlt : b ⟨k, hk'⟩ < b ⟨k + 1, hk⟩ := hb (Nat.lt_succ_self k)
      have hprev := ih hk'
      omega
  exact h j.val hij j.isLt

private theorem sum_fin_val (n : ℕ) :
    ∑ j : Fin n, (j.val : ℤ) = (n.choose 2 : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ j : Fin n, (j.val : ℤ)) + (n : ℤ) = ((n + 1).choose 2 : ℤ)
    rw [ih, Nat.choose_succ_succ' n 1, Nat.choose_one_right, Nat.cast_add, add_comm]

/-- For Proposition 6.1, the weight bounds the loss when the sorted tail is dominated by
strictly increasing orders. -/
theorem sorted_sum_le_of_majorant {n : ℕ}
    (d : Fin (n + 1) → ℤ) (b : Fin n → ℤ) (hb : StrictMono b)
    (hdb : ∀ j : Fin n, d (Tuple.sort d j.succ) ≤ b j) :
    ∑ j : Fin n, d (Tuple.sort d j.succ) ≤ (∑ j, b j) - (n.choose 2 : ℤ) + weight d := by
  let s := d ∘ Tuple.sort d
  let e (j : Fin n) : ℕ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (j.val + 1) ↦
    (s j.succ - s ⟨i.val + 1, by omega⟩).toNat + i.val)
  have hpoint (j : Fin n) : s j.succ ≤ b j - (j.val : ℤ) + (e j : ℤ) := by
    have hmin : (s j.succ + (j.val : ℤ) - b j).toNat ≤ e j := by
      refine (Finset.le_inf'_iff _ _).mpr ?_
      intro i _
      let k : Fin n := ⟨i.val, by omega⟩
      have hkj : k ≤ j := by
        change i.val ≤ j.val
        omega
      have hg := strictMono_fin_int_gap hb hkj
      have hmajor : s k.succ ≤ b k := hdb k
      have hn : 0 ≤ s j.succ - s k.succ :=
        sub_nonneg.mpr (Tuple.monotone_sort d (show k.succ ≤ j.succ from Nat.succ_le_succ hkj))
      change (s j.succ + (j.val : ℤ) - b j).toNat ≤ (s j.succ - s k.succ).toNat + k.val
      omega
    omega
  calc
    ∑ j : Fin n, d (Tuple.sort d j.succ) ≤ ∑ j : Fin n, (b j - (j.val : ℤ) + (e j : ℤ)) :=
      Finset.sum_le_sum fun j _ ↦ hpoint j
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_fin_val, weight, Nat.cast_sum]

end AbcDConjecture.Extended.Granville
