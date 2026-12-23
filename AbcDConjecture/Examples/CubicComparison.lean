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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import AbcDConjecture.Examples.Identities
import AbcDConjecture.Examples.OneSign
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic

/-! # Height and radical of the cubic family -/

open scoped BigOperators
open UniqueFactorizationMonoid

namespace AbcDConjecture.Examples

/-- The cubic identity in Remark 6.1 turns a positive `abc` triple into a four-term
relation with height `(a + b) ^ 3` and radical `radical (3 * a * b * (a + b))`. -/
public theorem cubic_comparison
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let x := cubicTuple (a : ℤ) b
    let c := a + b
    (Finset.univ.sup fun i ↦ (x i).natAbs) = c ^ 3 ∧
      radical (∏ i, (x i).natAbs) = radical (3 * a * b * c) ∧
      NoVanishingSubsum Finset.univ x ∧
      (Nat.Coprime a b → IsPrimitiveRelation Finset.univ x) ∧
      ∀ M : ℝ, 0 < M → ((radical (a * b * c) : ℕ) : ℝ) < c / M →
        (M / 3) ^ 3 * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ 3 <
          (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) := by
  intro x c
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hc' : (c : ℤ) = (a : ℤ) + b := Nat.cast_add a b
  have h₀ : (x 0).natAbs = a ^ 3 := by simp [x, cubicTuple, Int.natAbs_pow]
  have h₁ : (x 1).natAbs = b ^ 3 := by simp [x, cubicTuple, Int.natAbs_pow]
  have h₂ : (x 2).natAbs = 3 * a * b * c := by
    change (3 * (a : ℤ) * b * ((a : ℤ) + b)).natAbs = _
    rw [← hc']
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    rfl
  have h₃ : (x 3).natAbs = c ^ 3 := by
    change (-((a : ℤ) + b) ^ 3).natAbs = _
    rw [← hc', Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast]
  have hsum : ∑ i, x i = 0 := (homogeneous_identities (a : ℤ) b).1
  have hcube : a ^ 3 + b ^ 3 + 3 * a * b * c = c ^ 3 := by
    have h := hsum
    rw [Fin.sum_univ_four] at h
    change (a : ℤ) ^ 3 + (b : ℤ) ^ 3 + 3 * a * b * ((a : ℤ) + b) - ((a : ℤ) + b) ^ 3 = 0 at h
    rw [← hc'] at h
    exact_mod_cast sub_eq_zero.mp h
  have hheight : (Finset.univ.sup fun i ↦ (x i).natAbs) = c ^ 3 := by
    apply le_antisymm
    · apply Finset.sup_le_iff.mpr
      intro i _
      fin_cases i
      · exact h₀.trans_le (by omega)
      · exact h₁.trans_le (by omega)
      · exact h₂.trans_le (by omega)
      · exact h₃.le
    · rw [← h₃]
      exact Finset.le_sup (f := fun i ↦ (x i).natAbs) (Finset.mem_univ (3 : Fin 4))
  have hrad : radical (∏ i, (x i).natAbs) = radical (3 * a * b * c) := by
    have hprod : (∏ i, (x i).natAbs) = 3 * (a * b * c) ^ 4 := by
      rw [Fin.prod_univ_four, h₀, h₁, h₂, h₃]
      ring
    have hd : a * b * c ≠ 0 := by dsimp [c]; positivity
    rw [hprod, show 3 * a * b * c = 3 * (a * b * c) by ring,
      radical_eq_iff_primeFactors_eq, primeFactors_mul_eq_union (by decide) (pow_ne_zero _ hd),
      primeFactors_pow' (a * b * c), primeFactors_mul_eq_union (by decide) hd]
  have hpos (i : Fin 4) (hi : i ≠ 3) : 0 < x i := by
    fin_cases i
    · exact pow_pos ha' _
    · exact pow_pos hb' _
    · change 0 < 3 * (a : ℤ) * b * ((a : ℤ) + b)
      positivity
    · exact (hi rfl).elim
  refine ⟨hheight, hrad,
    noVanishingSubsum_of_pos_except Finset.univ x 3 hsum (fun i _ ↦ hpos i), ?_, ?_⟩
  · intro hab
    refine ⟨?_, hsum, ?_⟩
    · intro i _
      by_cases hi : i = 3
      · subst i
        exact neg_ne_zero.mpr (pow_ne_zero _ (add_pos ha' hb').ne')
      · exact (hpos i hi).ne'
    · have hcop : IsCoprime ((a : ℤ) ^ 3) ((b : ℤ) ^ 3) := hab.isCoprime.pow
      rw [← Finset.normalize_gcd, normalize_eq_one]
      exact hcop.isRelPrime (Finset.gcd_dvd (f := x) (Finset.mem_univ (0 : Fin 4)))
        (Finset.gcd_dvd (f := x) (Finset.mem_univ (1 : Fin 4)))
  · intro M hM hsmall
    rw [← mul_pow, hheight, Nat.cast_pow, hrad]
    let R : ℝ := (radical (3 * a * b * c) : ℕ)
    let S : ℝ := (radical (a * b * c) : ℕ)
    have hbound : R ≤ 3 * S := by
      dsimp only [R, S]
      have hdvd := radical_mul_dvd (a := (3 : ℕ)) (b := a * b * c)
      have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) hdvd
      rw [show 3 * a * b * c = 3 * (a * b * c) by ring]
      exact_mod_cast hle.trans (Nat.mul_le_mul_right _ (Nat.radical_le_self_iff.mpr (by decide)))
    have hlt : M / 3 * R < c := calc
      _ ≤ M / 3 * (3 * S) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = S * M := by ring
      _ < c := (lt_div_iff₀ hM).mp hsmall
    exact pow_lt_pow_left₀ hlt (by positivity) (by decide)

end AbcDConjecture.Examples
