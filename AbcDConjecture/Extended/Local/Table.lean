/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import AbcDConjecture.Extended.Weights
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Prime.Defs
import AbcDConjecture.Extended.Local.Sorted
import AbcDConjecture.Extended.Local.Units
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic.FinCases

/-! # The four-term valuation table following Theorem 2 -/

namespace AbcDConjecture.Extended

private theorem inf'_fin_one (f : Fin 1 → ℕ) :
    Finset.univ.inf' Finset.univ_nonempty f = f 0 := by
  apply Finset.inf'_eq_of_forall
  intro i _
  rw [Subsingleton.elim i 0]

private theorem inf'_fin_succ {n : ℕ} (f : Fin (n + 2) → ℕ) :
    Finset.univ.inf' Finset.univ_nonempty f =
      min (f 0) (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (n + 1) ↦ f i.succ)) := by
  apply le_antisymm
  · apply le_min
    · exact Finset.inf'_le f (Finset.mem_univ 0)
    · apply Finset.le_inf'
      intro i _
      exact Finset.inf'_le f (Finset.mem_univ i.succ)
  · apply Finset.le_inf'
    intro i _
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))

/-- Ordered valuations of a primitive four-term relation give the table after Theorem 2. -/
public theorem primeWeight_four_table
    (x : Fin 4 → ℤ) (hx : IsPrimitiveRelation Finset.univ x) {p : ℕ} (hp : p.Prime) :
    ∃ (σ : Equiv.Perm (Fin 4)) (u v : ℕ), u ≤ v ∧
      (fun i ↦ (x (σ i)).natAbs.factorization p) = ![0, 0, u, v] ∧
      primeWeight x p = min u 1 + min (min v (v - u + 1)) 2 ∧
      (u = 0 → v = 0 → primeWeight x p = 0) ∧
      (u = 0 → v = 1 → primeWeight x p = 1) ∧
      (u = 0 → 2 ≤ v → primeWeight x p = 2) ∧
      (0 < u → u = v → primeWeight x p = 2) ∧
      (0 < u → u < v → primeWeight x p = 3) := by
  let d (i : Fin 4) := (x i).natAbs.factorization p
  let s := d ∘ Tuple.sort d
  obtain ⟨i, j, hij, hi, hj⟩ := exists_two_not_dvd x hx hp
  have hcard : 1 < (Finset.univ.filter (fun k ↦ d k = 0)).card :=
    Finset.one_lt_card_iff.mpr ⟨i, j,
      (Finset.mem_filter_univ i).mpr (Nat.factorization_eq_zero_of_not_dvd hi),
      (Finset.mem_filter_univ j).mpr (Nat.factorization_eq_zero_of_not_dvd hj), hij⟩
  have h0 : s 0 = 0 := (sorted_eq_zero_iff d 0).mpr (by omega)
  have h1 : s 1 = 0 := (sorted_eq_zero_iff d 1).mpr hcard
  let u := s 2
  let v := s 3
  have hs : Monotone s := Tuple.monotone_sort d
  have huv : u ≤ v := hs (show (2 : Fin 4) ≤ 3 by decide)
  have hvec : s = ![0, 0, u, v] := by
    funext k
    fin_cases k
    · exact h0
    · exact h1
    · rfl
    · rfl
  -- Casting to integers does not change the increasing order tuple.
  let z (i : Fin 4) : ℤ := d i
  have hz : z ∘ Tuple.sort z = fun i ↦ (s i : ℤ) :=
    (Tuple.comp_sort_eq_comp_iff_monotone.mpr
      (show Monotone (z ∘ Tuple.sort d) from fun _ _ h ↦ Int.ofNat_le.mpr (hs h))).symm
  have hweight : primeWeight x p = min u 1 + min (min v (v - u + 1)) 2 := by
    change weight z = _
    unfold weight
    rw [hz, Fin.sum_univ_three]
    simp only [inf'_fin_succ]
    rw [inf'_fin_one, inf'_fin_one, inf'_fin_one]
    change
      ((s 1 : ℤ) - s 1).toNat + 0 +
        min (((u : ℤ) - s 1).toNat + 0) (((u : ℤ) - u).toNat + 1) +
        min (((v : ℤ) - s 1).toNat + 0)
          (min (((v : ℤ) - u).toNat + 1) (((v : ℤ) - v).toNat + 2)) = _
    have hsub : ((v : ℤ) - u).toNat = v - u := by omega
    simp [h1, hsub, min_assoc]
  refine ⟨Tuple.sort d, u, v, huv, hvec, hweight, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hweight]
  all_goals omega

end AbcDConjecture.Extended
