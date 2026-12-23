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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Lattice.Fold

/-! # Affine order weights extending Lemma 6.2(b) -/

namespace AbcDConjecture.Extended

/-- Scaling signed orders by a positive integer and translating does not lower their weight,
extending the scaling bound in Lemma 6.2(b). -/
public theorem weight_le_affine {n : ℕ}
    (d : Fin (n + 1) → ℤ) (b : ℤ) (k : ℕ) (hk : 0 < k) :
    weight d ≤ weight (fun i ↦ (k : ℤ) * d i + b) := by
  let a (x : ℤ) : ℤ := (k : ℤ) * x + b
  let s : Fin (n + 1) → ℤ := d ∘ Tuple.sort d
  have hk' : 0 < (k : ℤ) := by omega
  have ha : StrictMono a := by
    intro x y hxy
    exact Int.add_lt_add_right (mul_lt_mul_of_pos_left hxy hk') b
  have hs : Monotone s := Tuple.monotone_sort d
  have hsort : (a ∘ d) ∘ Tuple.sort (a ∘ d) = a ∘ s := by
    exact (Tuple.comp_sort_eq_comp_iff_monotone.mpr (ha.monotone.comp hs)).symm
  change weight d ≤ weight (a ∘ d)
  unfold weight
  rw [hsort]
  refine Finset.sum_le_sum fun j _ ↦ Finset.inf'_mono_fun fun i _ ↦ ?_
  let t : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  have ht : t ≤ j.succ := by
    change i.val + 1 ≤ j.val + 1
    omega
  change (s j.succ - s t).toNat + i.val ≤ (a (s j.succ) - a (s t)).toNat + i.val
  apply Nat.add_le_add_right
  apply Int.toNat_le_toNat
  simp only [a, Int.add_sub_add_right, ← Int.mul_sub]
  exact le_mul_of_one_le_left (Int.sub_nonneg.mpr (hs ht)) (by omega)

end AbcDConjecture.Extended
