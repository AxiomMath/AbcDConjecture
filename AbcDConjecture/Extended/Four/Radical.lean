/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Extended.Weights
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.Extended.Local.Properties
import AbcDConjecture.Extended.Local.Units
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Theorem 2: comparison with the ordinary radical -/

namespace AbcDConjecture.Extended

/-- §6, Proof of Theorem 2 (opening paragraph): on primitive relations each prime dividing a
coordinate contributes at least once. -/
public theorem radical_le_weightedRadical {n : ℕ}
    (a : Fin (n + 1) → ℤ) (ha : IsPrimitiveRelation Finset.univ a) (b : ℕ) :
    UniqueFactorizationMonoid.radical (∏ i, (a i).natAbs) ≤ weightedRadical b a := by
  classical
  rw [Nat.radical_eq_prod_primeFactors, weightedRadical]
  apply Finset.prod_le_prod (fun p hp ↦ ?_)
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨i, _, hi⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hdvd
  have hpos := hprime.factorization_pos_of_dvd
    (Int.natAbs_ne_zero.mpr (ha.1 i (Finset.mem_univ _))) hi
  obtain ⟨j, k, hjk, hj, hk⟩ := exists_two_not_dvd a ha hprime
  have h := (weight_properties (fun l ↦ (a l).natAbs.factorization p)
    ⟨j, k, hjk, Nat.factorization_eq_zero_of_not_dvd hj,
      Nat.factorization_eq_zero_of_not_dvd hk⟩).1
  have he : 0 < primeWeight a p := lt_of_lt_of_le (Finset.card_pos.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩) h
  simpa using Nat.pow_le_pow_right hprime.pos (i := 1) (he.trans_le (le_max_right b _))

end AbcDConjecture.Extended
