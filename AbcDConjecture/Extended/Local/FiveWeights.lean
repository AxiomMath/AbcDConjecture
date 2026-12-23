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
public import AbcDConjecture.Extended.Local.Definitions
import AbcDConjecture.Extended.Five.Theorem
import AbcDConjecture.Extended.Local.Beta
import AbcDConjecture.Extended.Local.Sorted
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Positivity.Basic

/-! # Consequences of Theorem 7.1: the W94 estimate for five terms -/

namespace AbcDConjecture.Extended

/-- Initial zero rows cost nothing; every other row costs at most its last candidate. -/
private theorem primeWeight_le_row_sum (x : Fin 5 → ℤ) (hx : IsPrimitiveRelation Finset.univ x)
    {p : ℕ} (hp : p.Prime) (hu : 2 ≤ unitCount x p) :
    primeWeight x p ≤ ∑ j : Fin 4, if j.val + 1 < unitCount x p then 0 else j.val := by
  let d (i : Fin 5) := (x i).natAbs.factorization p
  let z (i : Fin 5) : ℤ := d i
  let s := z ∘ Tuple.sort z
  have hsort : z ∘ Tuple.sort d = s :=
    Tuple.comp_sort_eq_comp_iff_monotone.mpr fun _ _ hij ↦
      Int.ofNat_le.mpr (Tuple.monotone_sort d hij)
  have hfilter : (Finset.univ.filter fun i ↦ d i = 0) =
      Finset.univ.filter (fun i ↦ ¬ p ∣ (x i).natAbs) := by
    ext i
    have hne : (x i).natAbs ≠ 0 := by simpa using hx.1 i (Finset.mem_univ i)
    simp only [Finset.mem_filter, d, Nat.factorization_eq_zero_iff, hp, not_true_eq_false,
      hne, or_false, false_or]
  have hzero (j : Fin 5) (hj : j.val < unitCount x p) : s j = 0 := by
    rw [← hsort]
    exact Int.ofNat_eq_zero.mpr ((sorted_eq_zero_iff d j).mpr (by
      rw [hfilter]
      exact hj))
  unfold primeWeight weight
  apply Finset.sum_le_sum
  intro j _
  let cost (i : Fin (j.val + 1)) := (s j.succ - s ⟨i.val + 1, by omega⟩).toNat + i.val
  change Finset.univ.inf' Finset.univ_nonempty cost ≤ _
  split_ifs with hj
  · calc
      _ ≤ cost 0 := Finset.inf'_le cost (Finset.mem_univ 0)
      _ = 0 := by
        change (s j.succ - s (1 : Fin 5)).toNat + 0 = 0
        rw [hzero j.succ hj, hzero 1 (by change 1 < unitCount x p; omega)]
        rfl
  · let last : Fin (j.val + 1) := ⟨j.val, Nat.lt_succ_self _⟩
    calc
      _ ≤ cost last := Finset.inf'_le cost (Finset.mem_univ last)
      _ = j.val := by change (s j.succ - s j.succ).toNat + j.val = _; simp

/-- The prime-dependent consequence of Theorem 7.1 gives W94 exponents `3, 5, 6` and exponent
`3 + ε` for pairwise coprime terms. -/
public theorem five_weights :
    (∀ (x : Fin 5 → ℤ), IsPrimitiveRelation Finset.univ x →
      ∀ p ∈ (∏ i, (x i).natAbs).primeFactors,
        let t := (Finset.univ.filter (fun i ↦ p ∣ (x i).natAbs)).card
        ((t = 1 ∧ wooleyExponent x p = 3) ∨ (t = 2 ∧ wooleyExponent x p = 5) ∨
          (t = 3 ∧ wooleyExponent x p = 6)) ∧ max 3 (primeWeight x p) ≤ wooleyExponent x p) ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : Fin 5 → ℤ, IsPrimitiveRelation Finset.univ x →
      NoVanishingSubsum Finset.univ x →
      ((Finset.univ.sup (fun i ↦ (x i).natAbs) : ℕ) : ℝ) ≤ C *
        ∏ p ∈ (∏ i, (x i).natAbs).primeFactors, (p : ℝ) ^ ((wooleyExponent x p : ℝ) + ε) ∧
      ((∀ i j, i ≠ j → (x i).natAbs.Coprime (x j).natAbs) →
        ((Finset.univ.sup (fun i ↦ (x i).natAbs) : ℕ) : ℝ) ≤
          C * ((UniqueFactorizationMonoid.radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ (3 + ε)) := by
  have hlocal (x : Fin 5 → ℤ) (hx : IsPrimitiveRelation Finset.univ x)
      (p : ℕ) (hp : p ∈ (∏ i, (x i).natAbs).primeFactors) :
      let t := (Finset.univ.filter (fun i ↦ p ∣ (x i).natAbs)).card
      ((t = 1 ∧ wooleyExponent x p = 3) ∨ (t = 2 ∧ wooleyExponent x p = 5) ∨
        (t = 3 ∧ wooleyExponent x p = 6)) ∧ max 3 (primeWeight x p) ≤ wooleyExponent x p := by
    let t := (Finset.univ.filter (fun i ↦ p ∣ (x i).natAbs)).card
    change ((t = 1 ∧ _) ∨ (t = 2 ∧ _) ∨ (t = 3 ∧ _)) ∧ _
    have hprime := Nat.prime_of_mem_primeFactors hp
    have ht : 0 < t := by
      obtain ⟨i, hi, hpi⟩ := hprime.prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hp)
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hpi⟩⟩
    have hcounts : t + unitCount x p = 5 := by
      simpa [t, unitCount] using
        (Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun i : Fin 5 ↦ p ∣ (x i).natAbs))
    obtain ⟨hu, hβ, -⟩ := wooleyExponent_properties (n := 4) (by decide) x hx hprime
    have hw := primeWeight_le_row_sum x hx hprime hu
    have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht_cases with ht1 | ht2 | ht3
    · have hu4 : unitCount x p = 4 := by omega
      have hb : wooleyExponent x p = 3 := by rw [hβ, hu4]; decide
      refine ⟨Or.inl ⟨ht1, hb⟩, ?_⟩
      rw [hb, max_le_iff]
      exact ⟨le_rfl, by simpa [Fin.sum_univ_four, hu4] using hw⟩
    · have hu3 : unitCount x p = 3 := by omega
      have hb : wooleyExponent x p = 5 := by rw [hβ, hu3]; decide
      refine ⟨Or.inr (Or.inl ⟨ht2, hb⟩), ?_⟩
      rw [hb, max_le_iff]
      exact ⟨by decide, by simpa [Fin.sum_univ_four, hu3] using hw⟩
    · have hu2 : unitCount x p = 2 := by omega
      have hb : wooleyExponent x p = 6 := by rw [hβ, hu2]; decide
      refine ⟨Or.inr (Or.inr ⟨ht3, hb⟩), ?_⟩
      rw [hb, max_le_iff]
      exact ⟨by decide, by simpa [Fin.sum_univ_four, hu2] using hw⟩
  refine ⟨hlocal, ?_⟩
  intro ε hε
  let δ := ε / 6
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨C₀, hC₀⟩ := five δ hδ
  let C := max C₀ 1
  have hC : 0 ≤ C := zero_le_one.trans (le_max_right C₀ 1)
  refine ⟨C, fun x hx hsub ↦ ?_⟩
  let P := ∏ i, (x i).natAbs
  have hpow : (weightedRadical 3 x : ℝ) ^ (1 + δ) =
      ∏ p ∈ P.primeFactors, (p : ℝ) ^ ((max 3 (primeWeight x p) : ℕ) * (1 + δ)) := by
    rw [weightedRadical, Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity)]
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_mul (Nat.cast_nonneg p)]
  have hprod : (weightedRadical 3 x : ℝ) ^ (1 + δ) ≤
      ∏ p ∈ P.primeFactors, (p : ℝ) ^ ((wooleyExponent x p : ℝ) + ε) := by
    rw [hpow]
    apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hβ : (wooleyExponent x p : ℝ) ≤ 6 := by
      exact_mod_cast (wooleyExponent_properties (n := 4) (by decide) x hx hprime).2.2.1
    have hw : ((max 3 (primeWeight x p) : ℕ) : ℝ) ≤ (wooleyExponent x p : ℝ) := by
      exact_mod_cast (hlocal x hx p hp).2
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hprime.one_lt.le)
    calc
      _ ≤ (wooleyExponent x p : ℝ) * (1 + δ) :=
        mul_le_mul_of_nonneg_right hw (by positivity)
      _ = (wooleyExponent x p : ℝ) + (wooleyExponent x p : ℝ) * δ := by rw [mul_add, mul_one]
      _ ≤ (wooleyExponent x p : ℝ) + 6 * δ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hβ hδ.le)
      _ = (wooleyExponent x p : ℝ) + ε := by
        dsimp only [δ]
        rw [← mul_div_assoc, mul_div_cancel_left₀ ε (by positivity)]
  have hbound := (hC₀ x hx hsub).trans
    ((mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hprod hC))
  refine ⟨hbound, fun hcop ↦ ?_⟩
  have hpowers : (∏ p ∈ P.primeFactors, (p : ℝ) ^ ((wooleyExponent x p : ℝ) + ε)) =
      ((UniqueFactorizationMonoid.radical P : ℕ) : ℝ) ^ (3 + ε) := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod,
      ← Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity)]
    apply Finset.prod_congr rfl
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have ht : (Finset.univ.filter (fun i ↦ p ∣ (x i).natAbs)).card ≤ 1 := by
      refine Finset.card_le_one_iff.mpr fun {i j} hi hj ↦ ?_
      by_contra hij
      have hd := Nat.dvd_gcd (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      exact hprime.not_dvd_one ((hcop i j hij).gcd_eq_one ▸ hd)
    have hb : wooleyExponent x p = 3 := by
      rcases (hlocal x hx p hp).1 with h | h | h
      · exact h.2
      · omega
      · omega
    simp [hb]
  exact hpowers ▸ hbound

end AbcDConjecture.Extended
