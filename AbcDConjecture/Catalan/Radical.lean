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
public import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.RingTheory.Radical.Basic

/-! # A height bound for the radical of a product of mixed powers -/

public section

open UniqueFactorizationMonoid (radical)

namespace AbcDConjecture

/-- If each positive power is at most `H`, the radical of their product is at most `H`
raised to the sum of the reciprocal exponents. -/
theorem radical_mixedPowers_le {ι : Type*} (J : Finset ι)
    (b q : ι → ℕ) (hb : ∀ i ∈ J, 0 < b i) (hq : ∀ i ∈ J, 0 < q i) {H : ℝ} (hH : 0 < H)
    (hpow : ∀ i ∈ J, ((b i ^ q i : ℕ) : ℝ) ≤ H) :
    ((radical (∏ i ∈ J, b i ^ q i) : ℕ) : ℝ) ≤ H ^ (∑ i ∈ J, (q i : ℝ)⁻¹) := by
  have hrad : radical (∏ i ∈ J, b i ^ q i) ≤ ∏ i ∈ J, b i := by
    calc
      radical (∏ i ∈ J, b i ^ q i) ≤ ∏ i ∈ J, radical (b i ^ q i) :=
        Nat.le_of_dvd
          (Finset.prod_pos fun _ _ ↦ Nat.pos_of_ne_zero UniqueFactorizationMonoid.radical_ne_zero)
          UniqueFactorizationMonoid.radical_prod_dvd
      _ ≤ ∏ i ∈ J, b i := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun i hi ↦ ?_
        rw [UniqueFactorizationMonoid.radical_pow _ (hq i hi).ne']
        exact Nat.radical_le_self_iff.mpr (hb i hi).ne'
  calc
    _ ≤ ((∏ i ∈ J, b i : ℕ) : ℝ) := Nat.cast_le.mpr hrad
    _ = ∏ i ∈ J, (b i : ℝ) := Nat.cast_prod _ _
    _ ≤ ∏ i ∈ J, H ^ (q i : ℝ)⁻¹ := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i hi ↦ ?_
      apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) hH.le (Nat.cast_pos.mpr (hq i hi))).mpr
      simpa only [Real.rpow_natCast, Nat.cast_pow] using hpow i hi
    _ = _ := (Real.rpow_sum_of_pos hH _ _).symm

end AbcDConjecture
