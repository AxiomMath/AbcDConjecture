/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Nat.Cast.Order.Ring

/-! # Power growth for the examples in Remark 6.1 -/

namespace AbcDConjecture.Examples

/-- A positive power eventually dominates any lower power, even after scaling its base
and coefficient. The index can be chosen positive and above any prescribed threshold. -/
public theorem power_growth {b K e : ℝ} {d : ℕ}
    (hb : 1 < b) (hK : 1 ≤ K) (hd : 0 < d) (he : e < (d : ℝ)) (C : ℝ) (n₀ : ℕ) :
    ∃ k : ℕ, n₀ ≤ k ∧ 0 < k ∧ C * (K * b ^ k) ^ max e 0 < (b ^ k) ^ d := by
  let t : ℝ := max e 0
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have ht : t < (d : ℝ) := max_lt he hd'
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hbase : 1 < b ^ ((d : ℝ) - t) := Real.one_lt_rpow hb (sub_pos.mpr ht)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C * K ^ t) hbase
  let k := max n₀ m + 1
  refine ⟨k, (le_max_left _ _).trans (Nat.le_succ _), Nat.succ_pos _, ?_⟩
  have hbk : 0 < b ^ k := pow_pos hb₀ _
  have hgap : C * K ^ t < (b ^ k) ^ ((d : ℝ) - t) := by
    rw [← Real.rpow_natCast b k, ← Real.rpow_mul hb₀.le, mul_comm (k : ℝ),
      Real.rpow_mul_natCast hb₀.le]
    exact hm.trans_le ((pow_le_pow_iff_right₀ hbase).2
      ((le_max_right n₀ m).trans (Nat.le_succ _)))
  calc
    C * (K * b ^ k) ^ t = (C * K ^ t) * (b ^ k) ^ t := by
      rw [Real.mul_rpow (zero_le_one.trans hK) hbk.le, mul_assoc]
    _ < (b ^ k) ^ ((d : ℝ) - t) * (b ^ k) ^ t :=
      mul_lt_mul_of_pos_right hgap (Real.rpow_pos_of_pos hbk _)
    _ = (b ^ k) ^ d := by
      rw [← Real.rpow_add hbk, sub_add_cancel, Real.rpow_natCast]

/-- Transfer lower height bounds and upper radical bounds to a strict comparison
at any prescribed index threshold. -/
public theorem power_growth_transfer {H R : ℕ → ℝ} {b K e : ℝ} {d n₀ : ℕ}
    (hb : 1 < b) (hK : 1 ≤ K) (hd : 0 < d) (he : e < (d : ℝ)) (C : ℝ)
    (hH : ∀ k ≥ n₀, (b ^ k) ^ d ≤ H k) (hR : ∀ k ≥ n₀, 1 ≤ R k ∧ R k ≤ K * b ^ k) :
    ∃ k : ℕ, n₀ ≤ k ∧ 0 < k ∧ C * (R k) ^ e < H k := by
  let D := max C 0
  have hD : 0 ≤ D := le_max_right _ _
  obtain ⟨k, hk, hkpos, hgrowth⟩ := power_growth hb hK hd he D n₀
  obtain ⟨hR₁, hRk⟩ := hR k hk
  have hR₀ : 0 ≤ R k := zero_le_one.trans hR₁
  refine ⟨k, hk, hkpos, ?_⟩
  calc
    C * (R k) ^ e ≤ D * (R k) ^ e :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR₀ _)
    _ ≤ D * (R k) ^ max e 0 :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR₁ (le_max_left _ _)) hD
    _ ≤ D * (K * b ^ k) ^ max e 0 :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR₀ hRk (le_max_right _ _)) hD
    _ < (b ^ k) ^ d := hgrowth
    _ ≤ H k := hH k hk

end AbcDConjecture.Examples
