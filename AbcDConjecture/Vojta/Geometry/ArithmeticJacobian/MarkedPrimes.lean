/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Basic
import AbcDConjecture.Transcendence.Arith.AlgHeight.Basic
import AbcDConjecture.Transcendence.Arith.AlgHeight.Int
import AbcDConjecture.Transcendence.Arith.AlgHeight.Operations
import AbcDConjecture.Transcendence.Arith.Place.Budget
import AbcDConjecture.Transcendence.Arith.Place.Value
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Finite.Range
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Marking primes

For a finite family of tests in a number field, an ordinary squarefree integer marks all
finite places where a nonzero test value fails to be a unit. Its height is bounded by the
sum of the heights of the tests, scaled by twice the field degree.
-/

namespace AbcDConjecture.Vojta.Geometry.ArithmeticJacobian

open AbcDConjecture.Transcendence.Arith Module

variable {K : Type} [Field K] [NumberField K]
variable {I : Type}

/-- Away from the marked places, every nonzero test is a unit. At each marked place,
the marker has valuation one in rational steps. -/
@[expose] public def Marks (r : ℕ) (x : I → K) : Prop :=
  ∀ v : FinPlace K,
    (v.abv r = 1 ∧ ∀ i, x i ≠ 0 → v.abv (x i) = 1) ∨
    v.abv r = (v.resPrime.val : ℝ)⁻¹

private lemma abv_one (v : FinPlace K) {n : ℕ} (h : ¬ v.resPrime.val ∣ n) :
    v.abv n = 1 := by
  have hn : (n : NumberField.RingOfIntegers K) ∉ v.asIdeal :=
    fun hn => h ((v.natCast_mem n).mp hn)
  simpa only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_natCast] using
    (v.abv_eq_one_iff _).mpr hn

private lemma marks_of_denom {x : I → K} {D : ℕ} (hd : 0 < D)
    (h : ∀ j, IsIntegral ℤ (D * Sum.elim x (fun i => (x i)⁻¹) j)) :
    Marks (∏ p ∈ D.primeFactors, p) x := by
  intro v
  by_cases hv : v.resPrime.val ∣ D
  · right
    rw [Nat.cast_prod, map_prod]
    rw [Finset.prod_eq_single_of_mem _ (Nat.mem_primeFactors.mpr
      ⟨v.resPrime.property, hv, hd.ne'⟩)]
    · exact v.abv_resPrime
    · intro q hq hne
      exact abv_one v fun e => hne ((Nat.prime_dvd_prime_iff_eq v.resPrime.property
        (Nat.prime_of_mem_primeFactors hq)).mp e).symm
  · left
    refine ⟨abv_one v (fun e => hv (dvd_trans e (Nat.prod_primeFactors_dvd D))), ?_⟩
    intro i hi
    have h' j := (FinPlace.isIntegral_iff _).mp (h j) v
    simp only [map_mul, abv_one v hv, one_mul] at h'
    refine le_antisymm (h' (.inl i)) ?_
    have h'' : v.abv ((x i)⁻¹) ≤ 1 := h' (.inr i)
    rwa [map_inv₀, inv_le_one_iff₀, or_iff_right (v.abv.pos hi).not_ge] at h''

/-- There is a positive integer marking the bad places of a finite family, with a height
bound in terms of the heights of the family. -/
public lemma exists_marker [Fintype I] (x : I → K) :
    ∃ r, 0 < r ∧ Marks r x ∧
      NumberField.absLogHeight₁ (r : K) ≤
        finrank ℚ K * (2 * ∑ i, NumberField.absLogHeight₁ (x i)) := by
  let y := Sum.elim x (fun i => (x i)⁻¹)
  obtain ⟨D, hd, hd₁, hd₂⟩ := Place.exists_denominator y (Set.finite_range _)
  let r := ∏ p ∈ D.primeFactors, p
  have hr : 0 < r := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd D) hd
  refine ⟨r, hr, marks_of_denom hd hd₂, ?_⟩
  have hr₁ : 1 ≤ (r : ℝ) := by simpa only [Nat.cast_one] using Nat.cast_le.mpr hr
  have hr₂ : (r : ℝ) ≤ D :=
    Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd D))
  rw [← Int.cast_natCast r, height_intCast, Int.norm_natCast, max_eq_right hr₁]
  refine ((Real.log_le_iff_le_exp (zero_lt_one.trans_le hr₁)).mpr (hr₂.trans hd₁)).trans ?_
  rw [← div_le_iff₀' (Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := K))),
    ← affineHeight_eq (Set.finite_range _)]
  refine (affineHeight_le_sum y).trans_eq ?_
  rw [Fintype.sum_sum_type, two_mul]
  simp only [y, Sum.elim_inl, Sum.elim_inr, height_inv]

end AbcDConjecture.Vojta.Geometry.ArithmeticJacobian
