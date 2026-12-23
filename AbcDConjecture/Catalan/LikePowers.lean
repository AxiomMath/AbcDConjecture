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
public import Mathlib.Data.Set.Finite.Basic
import AbcDConjecture.Arithmetic.Rs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-! # Joint finiteness of ordered equal-power sums and their exponent -/

public section

namespace AbcDConjecture

/-- Corollary 1: the ordered integer bases and the common exponent together range over a finite
set for a fixed split, above the three-times-binomial cutoff. -/
theorem finite_equalSums_integerPowers (r s : ℕ) (hr : 0 < r)
    (hs : 0 < s) (hm : 3 ≤ r + s) :
    {p : (Fin (r + s) → ℤ) × ℕ | 3 * (r + s).choose 3 < p.2 ∧
      Finset.univ.gcd (fun i ↦ (p.1 i).natAbs) = 1 ∧
      (∑ i, if i.val < r then p.1 i ^ p.2 else -(p.1 i ^ p.2)) = 0 ∧
      NoVanishingSubsum Finset.univ
        (fun i ↦ if i.val < r then p.1 i ^ p.2 else -(p.1 i ^ p.2))}.Finite := by
  let n := r + s - 1
  have hlen : n + 1 = r + s := Nat.sub_add_cancel (Nat.add_lt_add hr hs)
  have hcut := Nat.add_one_mul_choose_eq n 2
  rw [hlen, mul_comm _ (2 + 1)] at hcut
  have hfin := finite_signedPowers_of_large_exponent n (by dsimp [n]; omega)
  rw [hlen] at hfin
  apply hfin.subset
  rintro ⟨z, k⟩ ⟨hk, hg, hsum, hsub⟩
  have hk₀ : k ≠ 0 := by change 3 * (r + s).choose 3 < k at hk; omega
  let e (i : Fin (r + s)) : ℤˣ := if i.val < r then 1 else -1
  have he (i : Fin (r + s)) : (e i : ℤ) * z i ^ k =
      if i.val < r then z i ^ k else -(z i ^ k) := by
    by_cases hi : i.val < r <;> simp [e, hi]
  refine ⟨hcut.trans_lt hk, ?_, hg, e, by simpa only [he] using hsum, ?_⟩
  · intro i hi
    change z i = 0 at hi
    have hproper : ({i} : Finset (Fin (r + s))) ⊂ Finset.univ := by
      refine ssubset_of_subset_of_ne (Finset.subset_univ _) fun h ↦ ?_
      have hc := congrArg Finset.card h
      simp at hc
      omega
    exact hsub {i} (by simp) hproper (by simp [hi, zero_pow hk₀])
  · simpa only [he] using hsub

end AbcDConjecture
