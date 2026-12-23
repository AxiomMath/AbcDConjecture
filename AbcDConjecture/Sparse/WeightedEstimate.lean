/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Global
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.GCDMonoid.Finset
import AbcDConjecture.Arithmetic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat

/-! # The uniform coefficient-weighted height estimate in Remark 3 -/

namespace AbcDConjecture.Sparse

open UniqueFactorizationMonoid

/-- The height estimate used in Remark 3 is uniform in the power exponent. Its constant depends
only on the number of coefficients, their absolute product bound, and the error in Theorem 1. -/
public theorem weighted_power_height_estimate
    (m P : ℕ) (hm : 3 ≤ m) (hP : 0 < P) (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ι : Type*) [Fintype ι], Fintype.card ι = m →
      ∀ (c y : ι → ℤ) (d : ℕ), 0 < d → (∀ i, c i ≠ 0) → (∀ i, y i ≠ 0) →
        (∏ i, (c i).natAbs) ≤ P → Finset.univ.gcd (fun i ↦ (y i).natAbs) = 1 →
        (∑ i, c i * y i ^ d) = 0 → NoVanishingSubsum Finset.univ (fun i ↦ c i * y i ^ d) →
        let M : ℝ := (Finset.univ.sup fun i ↦ (y i).natAbs : ℕ)
        M ^ d ≤ K * M ^ ((m : ℝ) * (((m - 1).choose 2 : ℕ) + ε)) := by
  classical
  let n := m - 1
  have hn : 2 ≤ n := by omega
  let a : ℝ := (n.choose 2 : ℝ) + ε
  have ha : 0 ≤ a := add_nonneg (Nat.cast_nonneg _) hε.1.le
  obtain ⟨C, hC⟩ := global_integer_radical_bound n hn ε hε
  let C' : ℝ := max 1 C
  have hC' : 0 < C' := zero_lt_one.trans_le (le_max_left _ _)
  have hP' : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  refine ⟨(P : ℝ) * C' * (P : ℝ) ^ a,
    mul_pos (mul_pos hP' hC') (Real.rpow_pos_of_pos hP' _), ?_⟩
  intro ι _ hmι c y d _ hc hy hcoeff hbase hsum hsub
  let e : Fin (n + 1) ≃ ι := (Fintype.equivFinOfCardEq (by omega)).symm
  have he : Finset.univ.map e.toEmbedding = Finset.univ := Finset.map_univ_equiv e
  have hne : (Finset.univ : Finset ι).Nonempty :=
    ⟨e ⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
  let u (i : ι) := c i * y i ^ d
  have hu (i : ι) : u i ≠ 0 := mul_ne_zero (hc i) (pow_ne_zero _ (hy i))
  let g := Finset.univ.gcd u
  have hg_ne : g ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    exact fun hg ↦ hu i (Finset.gcd_eq_zero_iff.mp hg i hi)
  have hg_nonneg : 0 ≤ g := Finset.Int.finsetGcd_nonneg
  have hdiv (i : ι) : g ∣ u i := Finset.gcd_dvd (Finset.mem_univ i)
  let b (i : ι) := (hdiv i).choose
  have hb (i : ι) : u i = g * b i := (hdiv i).choose_spec
  have hbnz (i : ι) : b i ≠ 0 := fun h ↦ hu i (by rw [hb, h, mul_zero])
  have hbgcd : Finset.univ.gcd b = 1 := by
    apply (mul_eq_left₀ hg_ne).mp
    calc
      g * Finset.univ.gcd b = Finset.univ.gcd (fun i ↦ g * b i) := by
        rw [Finset.gcd_mul_left, Int.normalize_of_nonneg hg_nonneg]
      _ = g := Finset.gcd_congr rfl fun i _ ↦ (hb i).symm
  have hsum_mul (I : Finset ι) : g * (∑ i ∈ I, b i) = ∑ i ∈ I, u i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hb i).symm
  have hbsum : ∑ i, b i = 0 :=
    (mul_eq_zero.mp ((hsum_mul Finset.univ).trans hsum)).resolve_left hg_ne
  have hbsub : NoVanishingSubsum Finset.univ b := by
    intro I hI hproper hz
    exact hsub I hI hproper (by rw [← hsum_mul, hz, mul_zero])
  have habs (i : ι) : (u i).natAbs = g.natAbs * (b i).natAbs := by rw [hb, Int.natAbs_mul]
  -- For each prime, primitivity gives a base not divisible by that prime.
  have hg_dvd : g.natAbs ∣ ∏ i, (c i).natAbs := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    intro p k hp hpk
    obtain ⟨j, hj⟩ : ∃ j, ¬p ∣ (y j).natAbs := by
      by_contra h
      have hall : p ∣ Finset.univ.gcd (fun i ↦ (y i).natAbs) :=
        Finset.dvd_gcd fun i _ ↦ not_not.mp fun hi ↦ h ⟨i, hi⟩
      rw [hbase] at hall
      exact hp.not_dvd_one hall
    have hj' : ¬p ∣ (y j).natAbs ^ d := fun h ↦ hj (hp.dvd_of_dvd_pow h)
    have hdj : p ^ k ∣ (u j).natAbs := hpk.trans ⟨_, habs j⟩
    simp only [u, Int.natAbs_mul, Int.natAbs_pow] at hdj
    exact (hp.prime.pow_dvd_of_dvd_mul_right k hj' hdj).trans
      (Finset.dvd_prod_of_mem (fun i ↦ (c i).natAbs) (Finset.mem_univ j))
  have hcprod : 0 < ∏ i, (c i).natAbs :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Int.natAbs_ne_zero.mpr (hc i))
  have hgP : g.natAbs ≤ P := (Nat.le_of_dvd hcprod hg_dvd).trans hcoeff
  -- Removing the common factor cannot introduce primes, and powers do not add primes.
  have hbprod : (∏ i, (b i).natAbs) ∣ ∏ i, (u i).natAbs :=
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ⟨g.natAbs, (habs i).trans (mul_comm _ _)⟩
  have huprod : (∏ i, (u i).natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Int.natAbs_ne_zero.mpr (hu i)
  have hrad_dvd : radical (∏ i, (b i).natAbs) ∣ ∏ i, (c i).natAbs * (y i).natAbs := by
    refine (radical_dvd_radical hbprod huprod).trans (radical_prod_dvd.trans ?_)
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
    simp only [u, Int.natAbs_mul, Int.natAbs_pow]
    exact radical_mul_dvd.trans (mul_dvd_mul radical_dvd_self
      (radical_pow_dvd.trans radical_dvd_self))
  let M : ℕ := Finset.univ.sup fun i ↦ (y i).natAbs
  have hyprod : (∏ i, (y i).natAbs) ≤ M ^ m := by
    simpa only [Finset.card_univ, hmι] using
      Finset.prod_le_pow_card Finset.univ (fun i ↦ (y i).natAbs) M
        (fun _ hi ↦ Finset.le_sup (f := fun i ↦ (y i).natAbs) hi)
  let R : ℕ := radical (∏ i, (b i).natAbs)
  have hrad : R ≤ P * M ^ m := by
    rw [Finset.prod_mul_distrib] at hrad_dvd
    have hypos : 0 < ∏ i, (y i).natAbs :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Int.natAbs_ne_zero.mpr (hy i))
    exact (Nat.le_of_dvd (mul_pos hcprod hypos) hrad_dvd).trans (Nat.mul_le_mul hcoeff hyprod)
  let H : ℕ := Finset.univ.sup fun i ↦ (b i).natAbs
  have hMH : M ^ d ≤ P * H := by
    obtain ⟨j, hj, hM⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ (y i).natAbs)
    rw [Finset.sup'_eq_sup] at hM
    change M = (y j).natAbs at hM
    calc
      M ^ d = (y j).natAbs ^ d := by rw [hM]
      _ ≤ (c j).natAbs * (y j).natAbs ^ d :=
        Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (hc j))
      _ = g.natAbs * (b j).natAbs := by simpa only [u, Int.natAbs_mul, Int.natAbs_pow] using habs j
      _ ≤ P * H := Nat.mul_le_mul hgP (Finset.le_sup (f := fun i ↦ (b i).natAbs) hj)
  -- Transport the primitive relation to the index type of the global bound.
  let x : Fin (n + 1) → ℤ := b ∘ e
  have hx : IsPrimitiveRelation Finset.univ x := by
    refine ⟨fun i _ ↦ hbnz (e i), ?_, ?_⟩
    · have h := Finset.sum_map Finset.univ e.toEmbedding b
      rw [he] at h
      exact h.symm.trans hbsum
    · rw [Finset.gcd_def, show x = b ∘ e from rfl, ← Multiset.map_map,
        Multiset.map_univ_val_equiv, ← Finset.gcd_def]
      exact hbgcd
  have hxsub : NoVanishingSubsum Finset.univ x := by
    intro I hI hproper
    have hproper' : I.map e.toEmbedding ⊂ Finset.univ := by
      rw [← he]
      exact Finset.map_ssubset_map.mpr hproper
    simpa only [Finset.sum_map, x, Function.comp_apply, Equiv.coe_toEmbedding] using
      hbsub (I.map e.toEmbedding) hI.map hproper'
  have hsup : (Finset.univ.sup fun i ↦ (x i).natAbs) = H := by
    simpa only [he, x, H, Function.comp_def, Equiv.coe_toEmbedding] using
      (Finset.sup_map Finset.univ e.toEmbedding (fun i ↦ (b i).natAbs)).symm
  have hprod : (∏ i, (x i).natAbs) = ∏ i, (b i).natAbs := by
    simpa only [he, x, Function.comp_apply, Equiv.coe_toEmbedding] using
      (Finset.prod_map Finset.univ e.toEmbedding (fun i ↦ (b i).natAbs)).symm
  have hbound := hC x hx hxsub
  rw [hsup, hprod] at hbound
  have hheight : (H : ℝ) ≤ C' * (R : ℝ) ^ a :=
    hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hrad' : (R : ℝ) ≤ (P : ℝ) * (M : ℝ) ^ m := by exact_mod_cast hrad
  change (M : ℝ) ^ d ≤ (P : ℝ) * C' * (P : ℝ) ^ a * (M : ℝ) ^ ((m : ℝ) * a)
  calc
    (M : ℝ) ^ d ≤ (P : ℝ) * (H : ℝ) := by exact_mod_cast hMH
    _ ≤ (P : ℝ) * (C' * (R : ℝ) ^ a) := mul_le_mul_of_nonneg_left hheight hP'.le
    _ ≤ (P : ℝ) * (C' * ((P : ℝ) * (M : ℝ) ^ m) ^ a) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad' ha) hC'.le) hP'.le
    _ = _ := by
      rw [Real.mul_rpow hP'.le (pow_nonneg (Nat.cast_nonneg _) _),
        ← Real.rpow_natCast (M : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg M),
        ← mul_assoc, ← mul_assoc]

end AbcDConjecture.Sparse
