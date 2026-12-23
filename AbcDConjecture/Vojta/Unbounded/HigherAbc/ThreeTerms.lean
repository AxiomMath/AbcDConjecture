/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.HigherAbc.ExceptionalDegree
import AbcDConjecture.Vojta.Unbounded.FieldCost
import AbcDConjecture.Vojta.Unbounded.FieldTerms
import AbcDConjecture.Vojta.Unbounded.HigherAbc.Dehomogenization
import AbcDConjecture.Vojta.Unbounded.HigherAbc.ProjectiveInvariance
import AbcDConjecture.Vojta.Unbounded.HigherAbc.TripleBound
import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
import AbcDConjecture.Vojta.Unbounded.RadicalProperties
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.LinearOrder

/-! # Absolute abc for triples
-/

public section

namespace AbcDConjecture.Vojta.Unbounded

open MvPolynomial HigherAbc

/-- In the three-term case, the bounded height on the exceptional set lets us remove the
exceptional equation from the absolute abc inequality. -/
theorem absoluteTriple_of_computableExceptionalDegree {D} (abc : ComputableExceptionalDegree 2 D) :
    AbsoluteTriple := by
  intro c hc u hu
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hc)
  have hc' : 1 + 1 / ((N + 1 : ℕ) : ℝ) ≤ c := by
    rw [Nat.cast_add_one]
    exact (lt_sub_iff_add_lt'.mp hN).le
  obtain ⟨P, hne, hp, _, bound⟩ := abc.2 (N + 1) (Nat.succ_pos N)
  obtain ⟨C, h⟩ := bound u hu
  obtain ⟨q, hq, _, he⟩ := HigherAbc.slice (m := 1) le_rfl hne hp
  obtain ⟨L, hL⟩ := tripleBound hq
  let C' := max C (max L 0)
  refine ⟨C', fun E _ _ a hs nz => ?_⟩
  by_cases ok : aeval (a ∘ Fin.castSucc) P ≠ 0
  · exact (h E a hs nz ok).trans (add_le_add
      (mul_le_mul_of_nonneg_right hc' (radical_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_left ..) (cost_pos _ _).le))
  let t := (a 0)⁻¹
  have ht : t ≠ 0 := inv_ne_zero (nz _)
  have h0 : (t • a) 0 = 1 := inv_mul_cancel₀ (nz _)
  have hs' : ∑ i, (t • a) i = 0 := by
    simp only [Pi.smul_apply, ← Finset.smul_sum, hs, smul_zero]
  have hq0 : aeval ((t • a) ∘ Fin.succ ∘ Fin.castSucc) q = 0 := by
    refine (he E ((t • a) ∘ Fin.castSucc) h0).trans ?_
    rw [← not_ne_iff, avoid_smul_iff hp a ht]
    exact ok
  have hC : max L 0 ≤ C' := le_max_right ..
  calc
    tupleHeight a ≤ L := by rw [← tupleHeight_smul a ht]; exact hL E _ h0 hs' hq0
    _ ≤ C' := (le_max_left ..).trans hC
    _ ≤ C' * cost u E :=
      le_mul_of_one_le_right ((le_max_right ..).trans hC) (one_le_cost E hu.le)
    _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (zero_lt_one.trans hc).le (radical_nonneg a))

end AbcDConjecture.Vojta.Unbounded
