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
public import AbcDConjecture.Examples.Families
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import all AbcDConjecture.Arithmetic.Relation
import AbcDConjecture.Examples.Identities
import AbcDConjecture.Examples.OneSign
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.RingNF

/-! # Binary values with small radical in Remark 6.1 -/

public section

open scoped BigOperators
open UniqueFactorizationMonoid

namespace AbcDConjecture.Examples

/-- A primitive relation without a vanishing proper subsum, of height at least `z ^ d`
and with radical at most `10 * z`. -/
abbrev BinaryValueBounds {n : ℕ} (z d : ℕ) (x : Fin n → ℤ) : Prop :=
  IsPrimitiveRelation Finset.univ x ∧ NoVanishingSubsum Finset.univ x ∧
    z ^ d ≤ Finset.univ.sup (fun i ↦ (x i).natAbs) ∧ radical (∏ i, (x i).natAbs) ≤ 10 * z

private theorem primitive_of_one {n : ℕ} (x : Fin n → ℤ) (j : Fin n)
    (hj : x j = 1) (hsum : ∑ i, x i = 0) (hne : ∀ i, x i ≠ 0) :
    IsPrimitiveRelation Finset.univ x := by
  refine ⟨fun i _ ↦ hne i, hsum, ?_⟩
  have hd := Finset.gcd_dvd (f := x) (Finset.mem_univ j)
  rw [hj] at hd
  rw [← Finset.normalize_gcd, normalize_eq_one]
  exact isUnit_of_dvd_one hd

private theorem noSubsum_of_no_pairs (x : Fin 5 → ℤ) (hsum : ∑ i, x i = 0)
    (hne : ∀ i, x i ≠ 0) (hpair : ∀ i j, i ≠ j → x i + x j ≠ 0) :
    NoVanishingSubsum Finset.univ x := by
  have hsmall (t : Finset (Fin 5)) (ht : t.Nonempty) (hc : t.card ≤ 2) :
      ∑ i ∈ t, x i ≠ 0 := by
    have hc' := Finset.card_pos.mpr ht
    by_cases h : t.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      simpa using hne i
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (by omega : t.card = 2)
      simpa [hij] using hpair i j hij
  -- Either the subset or its complement has at most two entries.
  intro s hs hproper hzero
  by_cases hc : s.card ≤ 2
  · exact hsmall s hs hc hzero
  · have ht : (Finset.univ \ s).Nonempty := Finset.sdiff_nonempty.mpr hproper.not_ge
    have hct : (Finset.univ \ s).card ≤ 2 := by
      rw [Finset.card_sdiff_of_subset hproper.le, Finset.card_fin]
      omega
    apply hsmall _ ht hct
    rw [Finset.sum_sdiff_eq_sub hproper.le, hsum, hzero, sub_zero]

private theorem quintic_no_pairs (a t : ℤ) (hat : a + 1 = t) (ht : 8 ≤ t) :
    ∀ i j : Fin 5, i ≠ j → quinticTuple a 1 i + quinticTuple a 1 j ≠ 0 := by
  have ha₇ : 7 ≤ a := by omega
  have ha : 0 < a := by omega
  have ht₀ : 0 < t := by omega
  -- No positive coordinate equals either of the two negative magnitudes.
  have h₁ : 1 < 5 * a ^ 2 * t := by
    have h : 0 < a ^ 2 * t := by positivity
    nlinarith only [show 1 ≤ a ^ 2 * t by omega]
  have h₂ : 5 * a ^ 2 * t < a ^ 5 := by
    have hsq : (7 : ℤ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by decide) ha₇ 2
    have h : 5 * t < a ^ 3 := by
      nlinarith only [mul_le_mul_of_nonneg_right hsq ha.le, ha₇, hat]
    calc
      5 * a ^ 2 * t = (5 * t) * a ^ 2 := by ring
      _ < a ^ 3 * a ^ 2 := mul_lt_mul_of_pos_right h (by positivity)
      _ = a ^ 5 := by ring
  have hbase : 5 * a < t ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) ht₀.le, hat, ht]
  have h₃ : 5 * a ^ 2 * t < 5 * a * t ^ 3 := by
    have h : a < t ^ 2 := by omega
    calc
      5 * a ^ 2 * t = a * (5 * a * t) := by ring
      _ < t ^ 2 * (5 * a * t) := mul_lt_mul_of_pos_right h (by positivity)
      _ = 5 * a * t ^ 3 := by ring
  have h₄ : 5 * a * t ^ 3 < t ^ 5 := by
    calc
      5 * a * t ^ 3 < t ^ 2 * t ^ 3 := mul_lt_mul_of_pos_right hbase (by positivity)
      _ = t ^ 5 := by ring
  have h₅ : a ^ 5 < t ^ 5 := pow_lt_pow_left₀ (by omega) ha.le (by decide)
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | simp [quinticTuple, hat]; linarith only [h₁, h₂, h₃, h₄, h₅]

private theorem radical_product_le {z k p m e r : ℕ} (hz : 1 < z) (hpow : z = 2 ^ k)
    (hk : k ≠ 0) (hp : Nat.Prime p) (hm : m ≠ 0) (he : e ≠ 0) (hr : r ≠ 0) :
    radical ((p ^ m * z ^ e) * (z - 1) ^ r) ≤ (p * 2) * z := by
  have hpz : radical (p ^ m * z ^ e) ≤ p * 2 := by
    have hd := radical_mul_dvd (a := p ^ m) (b := z ^ e)
    rw [radical_pow_of_prime hp.prime hm, radical_pow _ he, hpow,
      radical_pow_of_prime Nat.prime_two.prime hk] at hd
    apply Nat.le_of_dvd (Nat.mul_pos hp.pos (by decide))
    simpa only [hpow, normalize_eq] using hd
  have hrz : radical ((z - 1) ^ r) ≤ z := by
    rw [radical_pow _ hr]
    exact (Nat.radical_le_self_iff.mpr (by omega)).trans (Nat.sub_le _ _)
  exact (Nat.le_of_dvd (by positivity) radical_mul_dvd).trans (Nat.mul_le_mul hpz hrz)

private theorem height_le_of_coordinate {n z d : ℕ} (x : Fin n → ℤ) (j : Fin n)
    (hj : x j = -(z : ℤ) ^ d) : z ^ d ≤ Finset.univ.sup (fun i ↦ (x i).natAbs) := by
  have h := Finset.le_sup (f := fun i ↦ (x i).natAbs) (Finset.mem_univ j)
  simpa [hj, Int.natAbs_pow] using h

/-- At `a = 2 ^ k - 1`, `b = 1`, all three binary families give primitive relations
with no vanishing proper subsum and a radical bounded linearly in `2 ^ k`. -/
theorem binary_values (k : ℕ) (hk : 3 ≤ k) :
    let z : ℕ := 2 ^ k
    let a : ℤ := (z : ℤ) - 1
    BinaryValueBounds z 3 (cubicTuple a 1) ∧
      BinaryValueBounds z 5 (quinticTuple a 1) ∧ BinaryValueBounds z 2 (conicTuple a 1) := by
  let z : ℕ := 2 ^ k
  let a : ℤ := (z : ℤ) - 1
  change BinaryValueBounds z 3 (cubicTuple a 1) ∧
    BinaryValueBounds z 5 (quinticTuple a 1) ∧ BinaryValueBounds z 2 (conicTuple a 1)
  have hz₈ : 8 ≤ z := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hk
  have hz : 1 < z := by omega
  have hz₈' : (8 : ℤ) ≤ z := by exact_mod_cast hz₈
  have hz_ne : z ≠ 0 := by omega
  have ha : 0 < a := by dsimp [a]; omega
  have hza : a + 1 = (z : ℤ) := sub_add_cancel _ _
  have habs : a.natAbs = z - 1 := by
    have h : ((z - 1 : ℕ) : ℤ) = a := Int.ofNat_sub hz.le
    rw [← h]
    rfl
  have hrad {p m e r : ℕ} (hp : Nat.Prime p) (hp₅ : p ≤ 5)
      (hm : m ≠ 0) (he : e ≠ 0) (hr : r ≠ 0) :
      radical ((p ^ m * z ^ e) * (z - 1) ^ r) ≤ 10 * z :=
    (radical_product_le hz rfl (by omega) hp hm he hr).trans
      (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨hc, hq, hn⟩ := homogeneous_identities a (1 : ℤ)
  have hc_pos (i : Fin 4) (hi : i ≠ 3) : 0 < cubicTuple a 1 i := by
    fin_cases i
    · exact pow_pos ha 3
    · exact (by decide : 0 < (1 : ℤ))
    · change 0 < 3 * a * 1 * (a + 1)
      positivity
    · exact (hi rfl).elim
  have hn_pos (i : Fin 4) (hi : i ≠ 3) : 0 < conicTuple a 1 i := by
    fin_cases i
    · exact pow_pos ha 2
    · change 0 < 2 * a * 1
      positivity
    · exact (by decide : 0 < (1 : ℤ))
    · exact (hi rfl).elim
  have hq_ne (i : Fin 5) : quinticTuple a 1 i ≠ 0 := by
    fin_cases i <;> simp [quinticTuple, hza, ha.ne', hz_ne]
  refine ⟨⟨primitive_of_one _ 1 rfl hc ?_,
      noVanishingSubsum_of_pos_except Finset.univ _ 3 hc (fun i _ ↦ hc_pos i),
      height_le_of_coordinate _ 3 (by simp [cubicTuple, hza]), ?_⟩,
    ⟨primitive_of_one _ 1 rfl hq hq_ne,
      noSubsum_of_no_pairs _ hq hq_ne (quintic_no_pairs a z hza hz₈'),
      height_le_of_coordinate _ 4 (by simp [quinticTuple, hza]), ?_⟩,
    ⟨primitive_of_one _ 2 rfl hn ?_,
      noVanishingSubsum_of_pos_except Finset.univ _ 3 hn (fun i _ ↦ hn_pos i),
      height_le_of_coordinate _ 3 (by simp [conicTuple, hza]), ?_⟩⟩
  · intro i
    by_cases hi : i = 3
    · subst i
      simp [cubicTuple, hza, hz_ne]
    · exact (hc_pos i hi).ne'
  · have hprod : (∏ i, (cubicTuple a 1 i).natAbs) = (3 ^ 1 * z ^ 4) * (z - 1) ^ 4 := by
      simp [Fin.prod_univ_four, cubicTuple, hza, Int.natAbs_mul, Int.natAbs_pow, habs]
      ring
    rw [hprod]
    exact hrad Nat.prime_three (by decide) (by decide) (by decide) (by decide)
  · have hprod : (∏ i, (quinticTuple a 1 i).natAbs) = (5 ^ 2 * z ^ 9) * (z - 1) ^ 8 := by
      simp [Fin.prod_univ_five, quinticTuple, hza, Int.natAbs_mul, Int.natAbs_pow, habs]
      ring
    rw [hprod]
    exact hrad Nat.prime_five (by decide) (by decide) (by decide) (by decide)
  · intro i
    by_cases hi : i = 3
    · subst i
      simp [conicTuple, hza, hz_ne]
    · exact (hn_pos i hi).ne'
  · have hprod : (∏ i, (conicTuple a 1 i).natAbs) = (2 ^ 1 * z ^ 2) * (z - 1) ^ 3 := by
      simp [Fin.prod_univ_four, conicTuple, hza, Int.natAbs_mul, Int.natAbs_pow, habs]
      ring
    rw [hprod]
    exact hrad Nat.prime_two (by decide) (by decide) (by decide) (by decide)

end AbcDConjecture.Examples
