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
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.Extended.Four.Theorem
import AbcDConjecture.Extended.Local.Table
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Monoid.NatCast
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.Ring.Basic

/-! # The bounded-gcd consequence of Theorem 2 for four terms -/

namespace AbcDConjecture.Extended

private theorem weightedRadical_le_factorial_mul_sq (B : ℕ) (x : Fin 4 → ℤ)
    (hx : IsPrimitiveRelation Finset.univ x)
    (hgcd : ∀ i j, i ≠ j → (x i).natAbs.gcd (x j).natAbs ≤ B) :
    weightedRadical 0 x ≤ B.factorial *
      UniqueFactorizationMonoid.radical (∏ i, (x i).natAbs) ^ 2 := by
  have hweight (p : ℕ) (hp : p.Prime) :
      primeWeight x p ≤ 3 ∧ (2 < primeWeight x p → p ≤ B) := by
    obtain ⟨σ, u, v, huv, hσ, hw, _⟩ := primeWeight_four_table x hx hp
    refine ⟨by omega, fun hw' ↦ ?_⟩
    have hu : 0 < u := by omega
    have h₂ : (x (σ 2)).natAbs.factorization p = u := by
      simpa using congrFun hσ (2 : Fin 4)
    have h₃ : (x (σ 3)).natAbs.factorization p = v := by
      simpa using congrFun hσ (3 : Fin 4)
    have hd₂ := Nat.dvd_of_factorization_pos (p := p) (by rw [h₂]; omega)
    have hd₃ := Nat.dvd_of_factorization_pos (p := p) (by rw [h₃]; omega)
    have hgpos := Nat.gcd_pos_of_pos_left (x (σ 3)).natAbs
      (Int.natAbs_pos.mpr (hx.1 (σ 2) (Finset.mem_univ _)))
    exact (Nat.le_of_dvd hgpos (Nat.dvd_gcd hd₂ hd₃)).trans
      (hgcd (σ 2) (σ 3) (σ.injective.ne (by decide)))
  let s := (∏ i, (x i).natAbs).primeFactors
  have hextra : (∏ p ∈ s with 2 < primeWeight x p, p) ≤ B.factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial B]
    refine Finset.prod_le_prod_of_subset_of_one_le₀ (fun p hp ↦ ?_)
      (fun p _ ↦ Nat.zero_le p) (fun p hp _ ↦ (Finset.mem_Ico.mp hp).1)
    obtain ⟨hps, hw⟩ := Finset.mem_filter.mp hp
    have hp' := Nat.prime_of_mem_primeFactors hps
    exact Finset.mem_Ico.mpr ⟨hp'.one_lt.le, Nat.lt_succ_of_le ((hweight p hp').2 hw)⟩
  rw [Nat.radical_eq_prod_primeFactors]
  calc
    weightedRadical 0 x = ∏ p ∈ s, p ^ primeWeight x p := by
      simp only [weightedRadical, zero_max, s]
    _ ≤ ∏ p ∈ s, (if 2 < primeWeight x p then p else 1) * p ^ 2 := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) (fun p hp ↦ ?_)
      have hp' := Nat.prime_of_mem_primeFactors hp
      by_cases h : 2 < primeWeight x p
      · rw [ite_eq_left h, ← pow_succ']
        exact pow_le_pow_right₀ hp'.one_lt.le (hweight p hp').1
      · rw [ite_eq_right h, one_mul]
        exact pow_le_pow_right₀ hp'.one_lt.le (Nat.le_of_not_gt h)
    _ = (∏ p ∈ s with 2 < primeWeight x p, p) * (∏ p ∈ s, p) ^ 2 := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_pow]
    _ ≤ B.factorial * (∏ p ∈ s, p) ^ 2 := Nat.mul_le_mul_right _ hextra

/-- With bounded pairwise gcds, the consequence of Theorem 2 has exponent `2 + ε`. -/
public theorem four_of_bounded_gcd (B : ℕ)
    (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, ∀ x : Fin 4 → ℤ, IsPrimitiveRelation Finset.univ x →
      NoVanishingSubsum Finset.univ x →
      (∀ i j, i ≠ j → (x i).natAbs.gcd (x j).natAbs ≤ B) →
      ((Finset.univ.sup (fun i ↦ (x i).natAbs) : ℕ) : ℝ) ≤
        C * ((UniqueFactorizationMonoid.radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ (2 + ε) := by
  have hhalf : 0 < ε / 2 := div_pos hε zero_lt_two
  obtain ⟨C, hC⟩ := four (ε / 2) hhalf
  refine ⟨max 1 C * (B.factorial : ℝ) ^ (1 + ε / 2), fun x hx hs hgcd ↦ ?_⟩
  let R : ℝ := (UniqueFactorizationMonoid.radical (∏ i, (x i).natAbs) : ℕ)
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hcmp : (weightedRadical 0 x : ℝ) ≤ (B.factorial : ℝ) * R ^ (2 : ℕ) := by
    have hcast := Nat.cast_le (α := ℝ).mpr (weightedRadical_le_factorial_mul_sq B x hx hgcd)
    simpa only [Nat.cast_mul, Nat.cast_pow, R] using hcast
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hcmp
    (add_nonneg zero_le_one hhalf.le)
  have hexp : ((2 : ℕ) : ℝ) * (1 + ε / 2) = 2 + ε := by ring
  calc
    _ ≤ C * (weightedRadical 0 x : ℝ) ^ (1 + ε / 2) := hC x hx hs
    _ ≤ max 1 C * (weightedRadical 0 x : ℝ) ^ (1 + ε / 2) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ max 1 C * ((B.factorial : ℝ) * R ^ (2 : ℕ)) ^ (1 + ε / 2) :=
      mul_le_mul_of_nonneg_left hpow (zero_le_one.trans (le_max_left _ _))
    _ = (max 1 C * (B.factorial : ℝ) ^ (1 + ε / 2)) * R ^ (2 + ε) := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg hR _), ← mul_assoc,
        ← Real.rpow_natCast_mul hR, hexp]

end AbcDConjecture.Extended
