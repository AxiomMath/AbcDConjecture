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
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Int.Basic

/-! # Two units at each prime: the observation before Lemma 6.2 applies in Section 9 -/

namespace AbcDConjecture.Extended

open scoped BigOperators

/-- As observed before Lemma 6.2, a prime cannot divide all the coordinates of a primitive
relation, nor all but one. -/
public theorem exists_two_not_dvd {ι : Type*} [Fintype ι]
    (x : ι → ℤ) (hx : IsPrimitiveRelation Finset.univ x) {p : ℕ} (hp : p.Prime) :
    ∃ i j, i ≠ j ∧ ¬ p ∣ (x i).natAbs ∧ ¬ p ∣ (x j).natAbs := by
  classical
  have hnot : ¬ ∀ i, p ∣ (x i).natAbs := by
    intro hall
    have hgcd : (p : ℤ) ∣ Finset.univ.gcd x :=
      Finset.dvd_gcd fun i _ => Int.natCast_dvd.mpr (hall i)
    rw [hx.2.2] at hgcd
    exact hp.not_dvd_one (Int.natCast_dvd.mp hgcd)
  obtain ⟨i, hi⟩ := Classical.not_forall.mp hnot
  by_contra h
  have hsum : (p : ℤ) ∣ ∑ j ∈ Finset.univ.erase i, x j := by
    refine Finset.dvd_sum fun j hj => Int.natCast_dvd.mpr ?_
    exact Classical.byContradiction fun hj' => h ⟨i, j, (Finset.ne_of_mem_erase hj).symm, hi, hj'⟩
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hx.2.1, zero_sub, dvd_neg] at hsum
  exact hi (Int.natCast_dvd.mp hsum)

end AbcDConjecture.Extended
