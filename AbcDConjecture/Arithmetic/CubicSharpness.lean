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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.RingTheory.Radical.NatInt
import all AbcDConjecture.Arithmetic.Relation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.RingTheory.Radical.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic

/-!
# Cubic sharpness of the four-term exponent

For powers `z` of three, the cubic relation has height at least `z^3` and radical at
most `3 * z`. Thus a bound with any fixed exponent strictly below three fails.
-/

open scoped BigOperators
open UniqueFactorizationMonoid

namespace AbcDConjecture

private def cubic (z : ℕ) : Fin 4 → ℤ :=
  ![(z : ℤ) ^ 3, -1, -((z : ℤ) - 1) ^ 3, -3 * (z : ℤ) * ((z : ℤ) - 1)]

private theorem noVanishingSubsum_of_neg_except {ι : Type*} [Fintype ι]
    (x : ι → ℤ) (j : ι) (hsum : ∑ i, x i = 0) (hneg : ∀ i ≠ j, x i < 0) :
    NoVanishingSubsum Finset.univ x := by
  classical
  intro s hs hproper hzero
  have hnegative (t : Finset ι) (ht : t.Nonempty) (hj : j ∉ t) : ∑ i ∈ t, x i < 0 :=
    Finset.sum_neg (fun i hi ↦ hneg i (fun h ↦ hj (h ▸ hi))) ht
  by_cases hj : j ∈ s
  · have ht : (Finset.univ \ s).Nonempty := Finset.sdiff_nonempty.mpr hproper.not_ge
    have hlt := hnegative (Finset.univ \ s) ht (by simp [hj])
    rw [Finset.sum_sdiff_eq_sub hproper.le, hsum, hzero, sub_zero] at hlt
    exact lt_irrefl _ hlt
  · exact (ne_of_lt (hnegative s hs hj)) hzero

private theorem cubic_relation (z : ℕ) (hz : 1 < z) :
    IsPrimitiveRelation Finset.univ (cubic z) ∧ NoVanishingSubsum Finset.univ (cubic z) := by
  have hz' : (1 : ℤ) < z := by exact_mod_cast hz
  have hzpos : (0 : ℤ) < z := lt_trans Int.zero_lt_one hz'
  have hypos : 0 < (z : ℤ) - 1 := sub_pos.mpr hz'
  have hsum : ∑ i, cubic z i = 0 := by
    rw [Fin.sum_univ_four]
    change (z : ℤ) ^ 3 + (-1) + (-((z : ℤ) - 1) ^ 3) + (-3 * z * ((z : ℤ) - 1)) = 0
    ring
  have hneg (i : Fin 4) (hi : i ≠ 0) : cubic z i < 0 := by
    fin_cases i
    · exact (hi rfl).elim
    · exact (by decide : (-1 : ℤ) < 0)
    · exact neg_lt_zero.mpr (pow_pos hypos 3)
    · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by decide) hzpos) hypos
  refine ⟨⟨?_, hsum, ?_⟩, noVanishingSubsum_of_neg_except _ 0 hsum hneg⟩
  · intro i _
    by_cases hi : i = 0
    · subst i
      exact pow_ne_zero _ hzpos.ne'
    · exact (hneg i hi).ne
  · have hd := Finset.gcd_dvd (f := cubic z) (Finset.mem_univ (1 : Fin 4))
    have hd' : Finset.univ.gcd (cubic z) ∣ (1 : ℤ) := by simpa [cubic] using hd
    rw [← Finset.normalize_gcd, normalize_eq_one]
    exact isUnit_of_dvd_one hd'

private theorem cubic_radical_le (k : ℕ) (z : ℕ) (hz : 1 < z) (hzpow : z = 3 ^ (k + 1)) :
    radical (∏ i, (cubic z i).natAbs) ≤ 3 * z := by
  have hy : ((z - 1 : ℕ) : ℤ) = (z : ℤ) - 1 := Int.ofNat_sub hz.le
  have hprod : (∏ i, (cubic z i).natAbs) = (3 * z ^ 4) * (z - 1) ^ 4 := by
    rw [Fin.prod_univ_four]
    change ((z : ℤ) ^ 3).natAbs * (-1 : ℤ).natAbs * (-((z : ℤ) - 1) ^ 3).natAbs *
      (-3 * (z : ℤ) * ((z : ℤ) - 1)).natAbs = _
    simp only [← hy, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_mul]
    change z ^ 3 * 1 * (z - 1) ^ 3 * (3 * z * (z - 1)) = _
    ring
  have hpow : radical (3 * z ^ 4) = 3 := by
    rw [hzpow, ← pow_mul, ← pow_succ', radical_pow_of_prime Nat.prime_three.prime (by omega)]
    rfl
  rw [hprod]
  have hd := radical_mul_dvd (a := 3 * z ^ 4) (b := (z - 1) ^ 4)
  rw [hpow, radical_pow _ (by decide : (4 : ℕ) ≠ 0)] at hd
  exact (Nat.le_of_dvd (by positivity) hd).trans
    (Nat.mul_le_mul_left 3 ((Nat.radical_le_self_iff.mpr (by omega)).trans (Nat.sub_le _ _)))

/-- No exponent strictly below three gives a uniform radical bound for primitive four-term
integer relations without a vanishing proper subsum. -/
public theorem abcd_sharpness :
    ∀ c : ℝ, c < 3 → ∀ C : ℝ, ∃ x : Fin 4 → ℤ, IsPrimitiveRelation Finset.univ x ∧
      NoVanishingSubsum Finset.univ x ∧ C * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ c <
        (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) := by
  intro c hc C
  let d : ℝ := max c 0
  let D : ℝ := max C 0
  have hd₀ : 0 ≤ d := le_max_right _ _
  have hd₃ : d < 3 := max_lt hc (by norm_num)
  have hD : 0 ≤ D := le_max_right _ _
  have hb : 1 < (3 : ℝ) ^ (3 - d) := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hd₃)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (D * (3 : ℝ) ^ d) hb
  let z : ℕ := 3 ^ (k + 1)
  have hz : 1 < z := one_lt_pow₀ (by decide) (by omega)
  have hzpos : (0 : ℝ) < z := by exact_mod_cast (zero_lt_one.trans hz)
  have hgrowth : D * (3 : ℝ) ^ d < (z : ℝ) ^ (3 - d) := by
    change _ < ((↑((3 : ℕ) ^ (k + 1))) : ℝ) ^ _
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm (↑(k + 1) : ℝ),
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    exact hk.trans_le (pow_le_pow_right₀ hb.le (Nat.le_succ _))
  let x := cubic z
  obtain ⟨hprim, hsub⟩ := cubic_relation z hz
  refine ⟨x, hprim, hsub, ?_⟩
  let R : ℝ := ↑(radical (∏ i, (x i).natAbs) : ℕ)
  have hR₁ : 1 ≤ R := by
    dsimp only [R]
    exact_mod_cast Nat.radical_pos (∏ i, (x i).natAbs)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR₁
  have hRz : R ≤ 3 * (z : ℝ) := by
    dsimp only [R]
    exact_mod_cast cubic_radical_le k z hz rfl
  have height : (z : ℝ) ^ (3 : ℕ) ≤ (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) := by
    have h := Finset.le_sup (f := fun i ↦ (x i).natAbs) (Finset.mem_univ (0 : Fin 4))
    change ((z : ℤ) ^ 3).natAbs ≤ _ at h
    rw [Int.natAbs_pow] at h
    change z ^ 3 ≤ _ at h
    exact_mod_cast h
  change C * R ^ c < _
  calc
    C * R ^ c ≤ D * R ^ c :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR₀ _)
    _ ≤ D * R ^ d :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR₁ (le_max_left _ _)) hD
    _ ≤ D * (3 * (z : ℝ)) ^ d :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR₀ hRz hd₀) hD
    _ = (D * (3 : ℝ) ^ d) * (z : ℝ) ^ d := by
      rw [Real.mul_rpow (by norm_num) hzpos.le, mul_assoc]
    _ < (z : ℝ) ^ (3 - d) * (z : ℝ) ^ d :=
      mul_lt_mul_of_pos_right hgrowth (Real.rpow_pos_of_pos hzpos _)
    _ = (z : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_add hzpos, sub_add_cancel]
      exact Real.rpow_natCast _ 3
    _ ≤ _ := height

end AbcDConjecture
