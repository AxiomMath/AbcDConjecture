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
import AbcDConjecture.Extended.Local.Cap
import AbcDConjecture.Extended.Local.Properties
import AbcDConjecture.Extended.Local.Units
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Group.Semigroup
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Defs.LinearOrder
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.Radical.NatInt

/-! # Comparison of Conjecture 3 with Theorem 1 -/

namespace AbcDConjecture.Extended

open UniqueFactorizationMonoid

private theorem weightedRadical_le_pow {n : ℕ} (x : Fin (n + 1) → ℤ) :
    weightedRadical 0 x ≤ radical (∏ i, (x i).natAbs) ^ n.choose 2 := by
  rw [weightedRadical, Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  rw [max_eq_right (Nat.zero_le _)]
  exact (pow_le_pow_iff_right₀ (Nat.prime_of_mem_primeFactors hp).one_lt).mpr
    (weight_bounds (fun i ↦ ((x i).natAbs.factorization p : ℤ))).2

private theorem weightedRadical_two {x : Fin (2 + 1) → ℤ}
    (hx : IsPrimitiveRelation Finset.univ x) :
    weightedRadical 0 x = radical (∏ i, (x i).natAbs) := by
  rw [weightedRadical, Nat.radical_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  obtain ⟨hp, hdiv, hne⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨k, hk, hpk⟩ := hp.prime.exists_mem_finset_dvd hdiv
  obtain ⟨i, j, hij, hi, hj⟩ := exists_two_not_dvd x hx hp
  let d : Fin (2 + 1) → ℕ := fun i ↦ (x i).natAbs.factorization p
  have hdk : 0 < d k := hp.factorization_pos_of_dvd (Finset.prod_ne_zero_iff.mp hne k hk) hpk
  have hcard : 0 < (Finset.univ.filter (fun i ↦ 0 < d i)).card :=
    Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hdk⟩⟩
  have hlow : 1 ≤ primeWeight x p := hcard.trans_le
    (weight_properties d ⟨i, j, hij, Nat.factorization_eq_zero_of_not_dvd hi,
      Nat.factorization_eq_zero_of_not_dvd hj⟩).1
  have hupp : primeWeight x p ≤ 1 := by
    change weight (fun i ↦ (d i : ℤ)) ≤ 1
    simpa only [Nat.choose_self] using (weight_bounds (fun i ↦ (d i : ℤ))).2
  simp [le_antisymm hupp hlow]

private theorem plainLevel_of_level {n : ℕ} (hn : 2 ≤ n) (h : Level n) : PlainLevel n := by
  intro ε hε
  have hN : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hδ : 0 < ε / (n.choose 2 : ℝ) := div_pos hε.1 hN
  obtain ⟨C, hC⟩ := h _ hδ
  refine ⟨max C 1, fun x hx hs ↦ (hC x hx hs).trans ?_⟩
  let R := radical (∏ i, (x i).natAbs)
  let t : ℝ := 1 + ε / (n.choose 2 : ℝ)
  have ht : 0 ≤ t := (add_pos zero_lt_one hδ).le
  have hcomp : (weightedRadical 0 x : ℝ) ≤ (R : ℝ) ^ n.choose 2 := by
    exact_mod_cast weightedRadical_le_pow x
  have hexp : (n.choose 2 : ℝ) * t = (n.choose 2 : ℝ) + ε := by
    dsimp [t]
    rw [mul_add, mul_one, mul_comm (n.choose 2 : ℝ), div_mul_cancel₀ ε hN.ne']
  have hpow : ((R : ℝ) ^ n.choose 2) ^ t = (R : ℝ) ^ ((n.choose 2 : ℝ) + ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg R), hexp]
  have hwt : 0 ≤ (weightedRadical 0 x : ℝ) ^ t := Real.rpow_nonneg (Nat.cast_nonneg _) t
  refine (mul_le_mul_of_nonneg_right (le_max_left C 1) hwt).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (Nat.cast_nonneg _) hcomp ht).trans_eq hpow)
    (zero_le_one.trans (le_max_right C 1))

/-- At level two, Conjecture 3 is equivalent to the bound of Theorem 1; at higher levels, it
implies that bound with a rescaled error. -/
public theorem compare_levels :
    (∀ n, 3 ≤ n → Level n → PlainLevel n) ∧ (Level 2 ↔ PlainLevel 2) := by
  refine ⟨fun n hn ↦ plainLevel_of_level (le_trans (by decide) hn),
    ⟨plainLevel_of_level le_rfl, ?_⟩⟩
  intro h ε hε
  have hδ : min ε (1 / 2) ∈ Set.Ioo 0 1 :=
    ⟨lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨C, hC⟩ := h _ hδ
  refine ⟨max C 1, fun x hx hs ↦ ?_⟩
  rw [weightedRadical_two hx]
  have hR : 1 ≤ ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) :=
    Nat.one_le_cast_iff_ne_zero.mpr radical_ne_zero
  have hbound := hC x hx hs
  rw [Nat.choose_self, Nat.cast_one] at hbound
  exact hbound.trans ((mul_le_mul_of_nonneg_right (le_max_left C 1)
    (Real.rpow_nonneg (zero_le_one.trans hR) _)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR (add_le_add_right (min_le_left _ _) 1))
      (zero_le_one.trans (le_max_right C 1))))

end AbcDConjecture.Extended
