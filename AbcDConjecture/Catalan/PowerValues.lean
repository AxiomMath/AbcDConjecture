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
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
import AbcDConjecture.Catalan.Fractions
import AbcDConjecture.Catalan.Radical
import AbcDConjecture.Catalan.UnitFractionSums
import AbcDConjecture.Geometry.General
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Pi.Interval
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.RingTheory.Radical.Basic

/-! # Multi-term Fermat–Catalan finiteness -/

public section

open scoped BigOperators
open UniqueFactorizationMonoid (radical)

namespace AbcDConjecture

/-- Theorem 4: for a fixed arity the primitive nondegenerate signed relations below the
reciprocal-exponent cutoff use only finitely many tuples of power values. -/
theorem finite_fermatCatalan_powerValues (n : ℕ) (hn : 3 ≤ n) :
    {v : Fin n → ℕ | ∃ b q : Fin n → ℕ, (∀ i, 0 < b i) ∧ (∀ i, 0 < q i) ∧
      (∀ i, v i = b i ^ q i) ∧ Finset.univ.gcd b = 1 ∧
      (∑ i, (q i : ℝ)⁻¹) < (((n - 1).choose 2 : ℕ) : ℝ)⁻¹ ∧
      ∃ e : Fin n → ℤˣ, (∑ i, (e i : ℤ) * (v i : ℤ)) = 0 ∧
        NoVanishingSubsum Finset.univ (fun i ↦ (e i : ℤ) * (v i : ℤ))}.Finite := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  let E : ℝ := (m.choose 2 : ℕ)
  have hE : 0 < E := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  by_cases hcut : (unitFractionSums (Fin (m + 1)) ∩ Set.Iio E⁻¹).Nonempty
  swap
  · refine Set.finite_empty.subset ?_
    rintro v ⟨_, q, _, hq, _, _, hsum, _⟩
    exact (hcut ⟨_, ⟨q, hq, rfl⟩, hsum⟩).elim
  obtain ⟨θ, hθ⟩ := (unitFractionSums_chain_and_max (Fin (m + 1))).2 E⁻¹ hcut
  have hθpos : 0 < θ := by
    obtain ⟨q, hq, rfl⟩ := hθ.1.1
    exact Finset.sum_pos (fun i _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (hq i))) Finset.univ_nonempty
  have hgap : E < θ⁻¹ := lt_inv_of_lt_inv₀ hθpos hθ.1.2
  let ε := (θ⁻¹ - E) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hgap)
  let a := (E + ε) * θ
  have ha : a < 1 := calc
    a < θ⁻¹ * θ := mul_lt_mul_of_pos_right (add_sub_div_two_lt hgap) hθpos
    _ = 1 := inv_mul_cancel₀ hθpos.ne'
  obtain ⟨C, hbound⟩ := (zeroSum_exceptionalLocus_threshold_and_radical_bound m (by omega)).2.2.2
    ε hε
  let K := max C 1
  have hK : 0 ≤ K := zero_le_one.trans (le_max_right ..)
  obtain ⟨B, hB⟩ := exists_nat_ge (K ^ (1 - a)⁻¹)
  refine (Set.finite_Iic (fun _ : Fin (m + 1) ↦ B)).subset ?_
  rintro v ⟨b, q, hb, hq, hv, hg, hsum, e, hzero, hsub⟩
  let y (i : Fin (m + 1)) := (e i : ℤ) * (v i : ℤ)
  have hvpos (i : Fin (m + 1)) : 0 < v i := hv i ▸ pow_pos (hb i) _
  have habs (i : Fin (m + 1)) : (y i).natAbs = v i := by
    simp only [y, Int.natAbs_mul, Int.units_natAbs, one_mul, Int.natAbs_natCast]
  have hprim : IsPrimitiveRelation Finset.univ y := by
    refine ⟨fun i _ ↦ mul_ne_zero (Units.ne_zero _) (Nat.cast_ne_zero.mpr (hvpos i).ne'),
      hzero, ?_⟩
    let d := Finset.univ.gcd y
    change d = 1
    have hd : d.natAbs = 1 := by
      by_contra h
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
      -- A prime common to the signed powers must divide every base.
      have hpb : p ∣ Finset.univ.gcd b := by
        refine Finset.dvd_gcd fun i hi ↦ hp.dvd_of_dvd_pow (n := q i) ?_
        rw [← hv i, ← habs i]
        exact Int.natCast_dvd.mp ((Int.natCast_dvd.mpr hpd).trans (Finset.gcd_dvd hi))
      exact hp.ne_one (Nat.dvd_one.mp (hg ▸ hpb))
    calc
      d = normalize d := Finset.normalize_gcd.symm
      _ = 1 := normalize_eq_one.mpr (Int.isUnit_iff_natAbs_eq.mpr hd)
  let H := Finset.univ.sup v
  have hcoord (i : Fin (m + 1)) : v i ≤ H := Finset.le_sup (Finset.mem_univ i)
  have hH : (1 : ℝ) ≤ H := by
    exact_mod_cast (hvpos ⟨0, Nat.zero_lt_succ m⟩).trans_le (hcoord _)
  let R : ℝ := (radical (∏ i, v i) : ℕ)
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hRle : R ≤ (H : ℝ) ^ θ := by
    have hrad := radical_mixedPowers_le Finset.univ b q (fun i _ ↦ hb i) (fun i _ ↦ hq i)
      (zero_lt_one.trans_le hH) (fun i _ ↦ by rw [← hv i]; exact_mod_cast hcoord i)
    have hsumle := hθ.2 (show (∑ i, (q i : ℝ)⁻¹) ∈ _ from ⟨⟨q, hq, rfl⟩, hsum⟩)
    calc
      R ≤ (H : ℝ) ^ (∑ i, (q i : ℝ)⁻¹) := by simpa only [← hv] using hrad
      _ ≤ (H : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le hH hsumle
  have hheight : (H : ℝ) ≤ K * (H : ℝ) ^ a := by
    calc
      (H : ℝ) ≤ C * R ^ (E + ε) := by simpa only [habs] using hbound y hprim hsub
      _ ≤ K * R ^ (E + ε) := mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hR _)
      _ ≤ K * ((H : ℝ) ^ θ) ^ (E + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR hRle (add_nonneg hE.le hε.le)) hK
      _ = K * (H : ℝ) ^ a := by rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_comm θ]
  have hHpos : (0 : ℝ) < H := zero_lt_one.trans_le hH
  have hdiff : (H : ℝ) ^ (1 - a) ≤ K := by
    rw [Real.rpow_sub hHpos, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hHpos _)]
    exact hheight
  have hHbound := (Real.le_rpow_inv_iff_of_pos hHpos.le hK (sub_pos.mpr ha)).mpr hdiff
  have hHB : H ≤ B := by exact_mod_cast hHbound.trans hB
  exact fun i ↦ (hcoord i).trans hHB

end AbcDConjecture
