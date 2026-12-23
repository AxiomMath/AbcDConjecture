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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.Radical.NatInt
import all AbcDConjecture.Arithmetic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Pi.Interval
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Basic

/-!
# Finiteness reductions for large exponents

A uniform bound on a signed-power relation bounds its exponent and its coordinates once the
exponent is above the growth rate on the right-hand side of the estimate.
-/

public section

open scoped BigOperators
open UniqueFactorizationMonoid (radical)

namespace AbcDConjecture.Arithmetic

/-- A uniform bound `M ^ k ≤ C * M ^ A`, with `M ≥ 2` and `k ≥ L > A`, bounds both
`M` and `k`. Thus any set of integer vectors and exponents satisfying these bounds is finite. -/
theorem finite_of_maxAbs_pow_le {m L : ℕ} {A C : ℝ} (hL : A < (L : ℝ)) (hC : 0 < C)
    (s : Set ((Fin m → ℤ) × ℕ))
    (hs : ∀ p ∈ s,
      let M := Finset.univ.sup fun i ↦ (p.1 i).natAbs
      2 ≤ M ∧ L ≤ p.2 ∧ (M : ℝ) ^ p.2 ≤ C * (M : ℝ) ^ A) : s.Finite := by
  obtain ⟨B, hB⟩ := exists_nat_ge (C ^ ((L : ℝ) - A)⁻¹)
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.log C / Real.log 2 + A)
  refine (Set.finite_Icc (a := (fun _ : Fin m ↦ -(B : ℤ), (0 : ℕ)))
    (b := (fun _ : Fin m ↦ (B : ℤ), N))).subset ?_
  intro p hp
  let M := Finset.univ.sup fun i ↦ (p.1 i).natAbs
  obtain ⟨hM, hk, hpow⟩ := hs p hp
  change 2 ≤ M at hM
  change (M : ℝ) ^ p.2 ≤ C * (M : ℝ) ^ A at hpow
  have hM₂ : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := lt_of_lt_of_le (by norm_num) hM₂
  have hδ : 0 < (L : ℝ) - A := sub_pos.mpr hL
  have hδk : (L : ℝ) - A ≤ (p.2 : ℝ) - A := sub_le_sub_right (by exact_mod_cast hk) A
  have hdiff : (M : ℝ) ^ ((p.2 : ℝ) - A) ≤ C := by
    rw [Real.rpow_sub hMp, Real.rpow_natCast, div_le_iff₀ (Real.rpow_pos_of_pos hMp A)]
    exact hpow
  have hMbound : M ≤ B := by
    have h := (Real.rpow_le_rpow_of_exponent_le ((by norm_num : (1 : ℝ) ≤ 2).trans hM₂)
      hδk).trans hdiff
    have h' := (Real.le_rpow_inv_iff_of_pos hMp.le hC.le hδ).mpr h
    exact_mod_cast h'.trans hB
  have hkbound : p.2 ≤ N := by
    have h := (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hM₂
      (hδ.le.trans hδk)).trans hdiff
    have hlog := (Real.rpow_le_iff_le_log (by norm_num : (0 : ℝ) < 2) hC).mp h
    have hlog₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have h' := (le_div_iff₀ hlog₂).mpr hlog
    exact_mod_cast ((sub_le_iff_le_add.mp h').trans hN)
  have hcoord (i : Fin m) : -(B : ℤ) ≤ p.1 i ∧ p.1 i ≤ (B : ℤ) := by
    have h : (p.1 i).natAbs ≤ B := (Finset.le_sup (Finset.mem_univ i)).trans hMbound
    exact abs_le.mp (by rw [Int.abs_eq_natAbs]; exact_mod_cast h)
  exact ⟨⟨fun i ↦ (hcoord i).1, Nat.zero_le _⟩, ⟨fun i ↦ (hcoord i).2, hkbound⟩⟩

private theorem natAbs_signedPower {m : ℕ} (e : Fin m → ℤˣ) (x : Fin m → ℤ) (k : ℕ)
    (i : Fin m) : ((e i : ℤ) * x i ^ k).natAbs = (x i).natAbs ^ k := by
  rw [Int.natAbs_mul, Int.units_natAbs, one_mul, Int.natAbs_pow]

private theorem primitive_signedPowers {m k : ℕ} {x : Fin m → ℤ} {e : Fin m → ℤˣ}
    (hx : ∀ i, x i ≠ 0) (hg : Finset.univ.gcd (fun i ↦ (x i).natAbs) = 1)
    (hsum : (∑ i, (e i : ℤ) * x i ^ k) = 0) :
    IsPrimitiveRelation Finset.univ (fun i ↦ (e i : ℤ) * x i ^ k) := by
  refine ⟨fun i _ ↦ mul_ne_zero (Units.ne_zero _) (pow_ne_zero _ (hx i)), hsum, ?_⟩
  let d := Finset.univ.gcd (fun i ↦ (e i : ℤ) * x i ^ k)
  change d = 1
  have hd : d.natAbs = 1 := by
    by_contra h
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h
    have hqg : q ∣ Finset.univ.gcd (fun i ↦ (x i).natAbs) := by
      refine Finset.dvd_gcd fun i hi ↦ hq.dvd_of_dvd_pow (n := k) (hqd.trans ?_)
      obtain ⟨a, ha⟩ := Finset.gcd_dvd (f := fun i ↦ (e i : ℤ) * x i ^ k) hi
      exact ⟨a.natAbs, by rw [← natAbs_signedPower e x k i, ha, Int.natAbs_mul]⟩
    exact hq.ne_one (Nat.dvd_one.mp (hg ▸ hqg))
  calc
    d = normalize d := Finset.normalize_gcd.symm
    _ = 1 := normalize_eq_one.mpr (Int.isUnit_iff_natAbs_eq.mpr hd)

private theorem two_le_maxAbs {m : ℕ} (hm : 3 ≤ m) {x : Fin m → ℤ} {e : Fin m → ℤˣ}
    {k : ℕ} (hx : ∀ i, x i ≠ 0) (hsum : (∑ i, (e i : ℤ) * x i ^ k) = 0)
    (hsub : NoVanishingSubsum Finset.univ (fun i ↦ (e i : ℤ) * x i ^ k)) :
    2 ≤ Finset.univ.sup fun i ↦ (x i).natAbs := by
  by_contra! h
  let u (i : Fin m) := (e i : ℤ) * x i ^ k
  have hsign (i : Fin m) : u i = 1 ∨ u i = -1 := by
    have hle : (x i).natAbs ≤ Finset.univ.sup (fun i ↦ (x i).natAbs) :=
      Finset.le_sup (f := fun j ↦ (x j).natAbs) (Finset.mem_univ i)
    have hxi : (x i).natAbs = 1 := by
      have := hx i
      omega
    have hu : (u i).natAbs = 1 := by
      change ((e i : ℤ) * x i ^ k).natAbs = 1
      rw [natAbs_signedPower, hxi, one_pow]
    omega
  have hnonzero : m ≠ 0 := by omega
  have hzero : (∑ i, u i) = 0 := hsum
  have hplus : ∃ i, u i = 1 := by
    by_contra! hnone
    have hall (i : Fin m) : u i = -1 := (hsign i).resolve_left (hnone i)
    exact hnonzero (by simpa [hall] using hzero)
  have hminus : ∃ i, u i = -1 := by
    by_contra! hnone
    have hall (i : Fin m) : u i = 1 := (hsign i).resolve_right (hnone i)
    exact hnonzero (by simpa [hall] using hzero)
  obtain ⟨i, hi⟩ := hplus
  obtain ⟨j, hj⟩ := hminus
  have hij : i ≠ j := by
    intro heq
    rw [heq, hj] at hi
    norm_num at hi
  have hproper : ({i, j} : Finset (Fin m)) ⊂ Finset.univ := by
    refine ssubset_of_subset_of_ne (Finset.subset_univ _) ?_
    intro heq
    have hc := congrArg Finset.card heq
    simp [hij] at hc
    omega
  refine hsub {i, j} (by simp) hproper ?_
  change (∑ l ∈ {i, j}, u l) = 0
  rw [Finset.sum_pair hij, hi, hj]
  norm_num

/-- A radical estimate with exponent `a` implies finiteness of primitive signed-power
solutions in arity `m ≥ 3` at any cutoff `L > m * a`. The estimate is a local hypothesis. -/
theorem finite_signedPowers_of_radical_bound
    {m L : ℕ} (hm : 3 ≤ m) {a C : ℝ}
    (ha : 0 ≤ a) (hL : (m : ℝ) * a < (L : ℝ))
    (hbound : ∀ y : Fin m → ℤ, IsPrimitiveRelation Finset.univ y →
      NoVanishingSubsum Finset.univ y → (Finset.univ.sup fun i ↦ (y i).natAbs : ℕ) ≤
        C * ((radical (∏ i, (y i).natAbs) : ℕ) : ℝ) ^ a) :
    {p : (Fin m → ℤ) × ℕ | L ≤ p.2 ∧ (∀ i, p.1 i ≠ 0) ∧
      Finset.univ.gcd (fun i ↦ (p.1 i).natAbs) = 1 ∧ ∃ e : Fin m → ℤˣ,
        (∑ i, (e i : ℤ) * p.1 i ^ p.2) = 0 ∧
        NoVanishingSubsum Finset.univ (fun i ↦ (e i : ℤ) * p.1 i ^ p.2)}.Finite := by
  refine finite_of_maxAbs_pow_le hL (C := max C 1) (lt_of_lt_of_le zero_lt_one (le_max_right ..))
    _ ?_
  rintro ⟨x, k⟩ ⟨hk, hx, hg, e, hsum, hsub⟩
  let M := Finset.univ.sup fun i ↦ (x i).natAbs
  let y (i : Fin m) := (e i : ℤ) * x i ^ k
  have hM : 2 ≤ M := two_le_maxAbs hm hx hsum hsub
  refine ⟨hM, hk, ?_⟩
  change (M : ℝ) ^ k ≤ max C 1 * (M : ℝ) ^ ((m : ℝ) * a)
  have hk₀ : k ≠ 0 := by
    have hLp : (0 : ℝ) < L := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg m) ha) hL
    have hkp : (0 : ℝ) < k := hLp.trans_le (by exact_mod_cast hk)
    exact_mod_cast hkp.ne'
  have habs (i : Fin m) : (y i).natAbs = (x i).natAbs ^ k := natAbs_signedPower e x k i
  have hheight : M ^ k ≤ Finset.univ.sup fun i ↦ (y i).natAbs := by
    have hMpos : (⊥ : ℕ) < M := Nat.zero_lt_two.trans_le hM
    obtain ⟨i, hi, hMi⟩ := (Finset.le_sup_iff hMpos).mp (le_refl M)
    calc
      M ^ k ≤ (x i).natAbs ^ k := Nat.pow_le_pow_left hMi k
      _ = (y i).natAbs := (habs i).symm
      _ ≤ _ := Finset.le_sup (f := fun j ↦ (y j).natAbs) hi
  have hrad : radical (∏ i, (y i).natAbs) ≤ M ^ m := by
    simp only [habs, Finset.prod_pow, UniqueFactorizationMonoid.radical_pow _ hk₀]
    have hne : (∏ i, (x i).natAbs) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      simpa using hx i
    refine ((Nat.radical_le_self_iff).2 hne).trans ?_
    simpa using Finset.prod_le_pow_card Finset.univ (fun i ↦ (x i).natAbs) M
      (fun _ hi ↦ Finset.le_sup (f := fun j ↦ (x j).natAbs) hi)
  have hy := hbound y (primitive_signedPowers hx hg hsum) hsub
  calc
    (M : ℝ) ^ k ≤ (Finset.univ.sup fun i ↦ (y i).natAbs : ℕ) := by exact_mod_cast hheight
    _ ≤ C * ((radical (∏ i, (y i).natAbs) : ℕ) : ℝ) ^ a := hy
    _ ≤ max C 1 * ((radical (∏ i, (y i).natAbs) : ℕ) : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ max C 1 * (M : ℝ) ^ ((m : ℝ) * a) := by
      rw [Real.rpow_mul (Nat.cast_nonneg M), Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad) ha)
        (zero_le_one.trans (le_max_right ..))

/-- A uniform radical bound for primitive relations implies finiteness of nondegenerate
signed-power solutions with exponent greater than `K = (n+1) * n.choose 2`.
Choosing `ε = 1 / (2(n+1))` gives the height exponent `K + 1/2`. -/
theorem rs_of_integer_bound (n : ℕ) (hn : 2 ≤ n)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : Fin (n + 1) → ℤ,
      IsPrimitiveRelation Finset.univ x → NoVanishingSubsum Finset.univ x →
      (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) ≤
        C * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ ((n.choose 2 : ℝ) + ε)) :
    {p : (Fin (n + 1) → ℤ) × ℕ | (n + 1) * n.choose 2 < p.2 ∧ (∀ i, p.1 i ≠ 0) ∧
      Finset.univ.gcd (fun i ↦ (p.1 i).natAbs) = 1 ∧ ∃ e : Fin (n + 1) → ℤˣ,
        (∑ i, (e i : ℤ) * p.1 i ^ p.2) = 0 ∧
        NoVanishingSubsum Finset.univ (fun i ↦ (e i : ℤ) * p.1 i ^ p.2)}.Finite := by
  let ε : ℝ := (1 / 2) / (n + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C, hC⟩ := hbound ε hε
  have hL : ((n + 1 : ℕ) : ℝ) * ((n.choose 2 : ℝ) + ε) <
      (((n + 1) * n.choose 2 + 1 : ℕ) : ℝ) := by
    push_cast
    rw [mul_add, show (n + 1 : ℝ) * ε = 1 / 2 by
      dsimp [ε]; rw [mul_comm, div_mul_cancel₀ _ (by positivity)]]
    exact add_lt_add_right (by norm_num : (1 / 2 : ℝ) < 1) _
  exact finite_signedPowers_of_radical_bound (by omega) (add_nonneg (Nat.cast_nonneg _) hε.le)
    hL hC

end AbcDConjecture.Arithmetic
