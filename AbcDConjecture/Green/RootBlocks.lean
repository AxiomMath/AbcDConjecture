/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Green.Blocks
public import AbcDConjecture.Green.Partition
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Algebraic.Basic

/-! # Descent from proportional powers to block coefficients

Over an algebraically closed base field, a ratio whose positive power is a base-field scalar
is itself a base-field scalar. Thus a cancelling partition of the powers gives a block
parametrization of the original tuple with cancelling coefficient power sums.
-/

public section

open scoped BigOperators

namespace AbcDConjecture.Green

/-- Active fibers of the block map are the blocks of a proportionality partition. -/
@[simp] theorem blockFiber_some_eq_blockIndices {ι G : Type*} [Fintype ι] [DecidableEq G]
    (label : ι → Option G) (b : G) : blockFiber label (some b) = blockIndices label b :=
  Finset.ext fun _ ↦ mem_blockFiber.trans mem_blockIndices.symm

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]

private theorem exists_scalar_of_pow_eq {x : K} {a : k} {d : ℕ} (hd : 0 < d)
    (hx : x ^ d = algebraMap k K a) : ∃ c : k, algebraMap k K c = x ∧ c ^ d = a := by
  have ha : IsAlgebraic k (x ^ d) := hx.symm ▸ isAlgebraic_algebraMap a
  have hm := mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hd ha)
  rw [(algebraicClosure k K).eq_bot_of_isAlgClosed_of_isAlgebraic] at hm
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
  refine ⟨c, hc, FaithfulSMul.algebraMap_injective k K ?_⟩
  rw [map_pow, hc, hx]

/-- Lift a proportionality partition of the powers to coefficients for the original tuple.
The coefficients on active slots are nonzero, and their powers sum to zero in each block. -/
theorem ProportionalPartition.exists_rootCoeffs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ι → K} {d : ℕ} (P : ProportionalPartition k (fun i ↦ h i ^ d)) (hd : 0 < d) :
    ∃ c : ι → k,
      (∀ i, P.group i = none → h i = 0 ∧ c i = 0) ∧
      (∀ i (b : P.reps), P.group i = some b →
        c i ≠ 0 ∧ h i = c i • h b ∧ c i ^ d = P.coeff i) ∧
      (∀ b : P.reps, (∑ i ∈ blockFiber P.group (some b), c i ^ d) = 0) := by
  have hpoint (i : ι) : ∃ a : k,
      (P.group i = none → h i = 0 ∧ a = 0) ∧
      (∀ b : P.reps, P.group i = some b →
        a ≠ 0 ∧ h i = a • h b ∧ a ^ d = P.coeff i) := by
    cases hi : P.group i with
    | none =>
      exact ⟨0, fun _ ↦ ⟨eq_zero_of_pow_eq_zero (P.inactive hi).1, rfl⟩, by simp⟩
    | some b =>
      have hb : h b ≠ 0 := fun hz ↦ P.independent.ne_zero b (by simp [hz, hd.ne'])
      obtain ⟨ha, hp⟩ := P.active hi
      have hpow : (h i / h b) ^ d = algebraMap k K (P.coeff i) := by
        rw [div_pow, div_eq_iff (pow_ne_zero d hb)]
        simpa only [Algebra.smul_def] using hp
      obtain ⟨a, hmap, hapow⟩ := exists_scalar_of_pow_eq hd hpow
      have hane : a ≠ 0 := fun hz ↦ ha (by rw [← hapow, hz, zero_pow hd.ne'])
      have hrel : h i = a • h b := by rw [Algebra.smul_def, hmap, div_mul_cancel₀ _ hb]
      refine ⟨a, by simp, fun b' he ↦ ?_⟩
      have hbb' := Option.some.inj he
      subst b'
      exact ⟨hane, hrel, hapow⟩
  let c (i : ι) : k := (hpoint i).choose
  have hc (i : ι) := (hpoint i).choose_spec
  refine ⟨c, fun i ↦ (hc i).1, fun i ↦ (hc i).2, fun b ↦ ?_⟩
  rw [blockFiber_some_eq_blockIndices, ← P.sum_coeff b]
  exact Finset.sum_congr rfl fun i hi ↦ ((hc i).2 b (mem_blockIndices.mp hi)).2.2

end AbcDConjecture.Green
