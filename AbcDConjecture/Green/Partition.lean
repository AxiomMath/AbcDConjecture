/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Quot

/-! # Cancellation in proportionality classes

A finite zero-sum family whose nonzero, pairwise nonproportional subfamilies are
linearly independent splits into cancelling blocks of proportional entries.
-/

public section

open scoped BigOperators

namespace AbcDConjecture.Green

variable {ι G : Type*} [Fintype ι]

/-- The indices assigned to a given block. Indices assigned to `none` are inactive. -/
def blockIndices [DecidableEq G] (g : ι → Option G) (b : G) : Finset ι :=
  Finset.univ.filter fun i => g i = some b

@[simp] theorem mem_blockIndices [DecidableEq G] {g : ι → Option G} {b : G} {i : ι} :
    i ∈ blockIndices g b ↔ g i = some b := by
  simp [blockIndices]

variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]

/-- A partition of the nonzero terms by proportionality, with coefficients cancelling in each
block. A block is indexed by its representative `b : reps` and its vector is `f b`. -/
structure ProportionalPartition (f : ι → V) where
  reps : Finset ι
  group : ι → Option reps
  coeff : ι → K
  inactive : ∀ {i}, group i = none → f i = 0 ∧ coeff i = 0
  active : ∀ {i b}, group i = some b → coeff i ≠ 0 ∧ f i = coeff i • f b
  group_rep : ∀ b : reps, group b = some b
  independent : LinearIndependent K (fun b : reps => f b)
  same_group_iff : ∀ {i j b}, group i = some b →
    (group j = some b ↔ ∃ a : K, a ≠ 0 ∧ f j = a • f i)
  sum_coeff : ∀ b : reps, (∑ i ∈ blockIndices group b, coeff i) = 0
  one_lt_card : ∀ b : reps, 1 < (blockIndices group b).card

/-- If every subfamily of pairwise nonproportional nonzero vectors is linearly independent, a
zero-sum family admits a partition into proportionality classes, each of size at least two. -/
theorem exists_proportionalPartition (f : ι → V)
    (hind : ∀ s : Finset ι, (∀ i ∈ s, f i ≠ 0) →
      (s : Set ι).Pairwise (fun i j => ¬ ∃ a : K, a ≠ 0 ∧ f i = a • f j) →
      LinearIndependent K (fun i : s => f i))
    (hsum : ∑ i, f i = 0) : Nonempty (ProportionalPartition K f) := by
  classical
  -- Choose a representative of each proportionality class, then retain the nonzero classes.
  let s : Setoid ι :=
    { r := fun i j => ∃ a : K, a ≠ 0 ∧ f i = a • f j
      iseqv := by
        refine ⟨fun i => ⟨1, one_ne_zero, (one_smul K (f i)).symm⟩, ?_, ?_⟩
        · rintro i j ⟨a, ha, hij⟩
          refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
          rw [hij, smul_smul, inv_mul_cancel₀ ha, one_smul]
        · rintro i j k ⟨a, ha, hij⟩ ⟨b, hb, hjk⟩
          exact ⟨a * b, mul_ne_zero ha hb, by rw [hij, hjk, smul_smul]⟩ }
  let q := Quotient.mk s
  let rep (i : ι) := (q i).out
  have hqrep (i : ι) : q (rep i) = q i := Quotient.out_eq _
  have hrep (i : ι) : ∃ a : K, a ≠ 0 ∧ f i = a • f (rep i) :=
    Quotient.exact (hqrep i).symm
  have hrel_nonzero {i j : ι} (h : q i = q j) (hi : f i ≠ 0) : f j ≠ 0 := by
    obtain ⟨a, _, ha⟩ : ∃ a : K, a ≠ 0 ∧ f i = a • f j := Quotient.exact h
    exact fun hz => hi (by rw [ha, hz, smul_zero])
  let S := (Finset.univ.filter fun i => f i ≠ 0).image rep
  have hmem (i : ι) (hi : f i ≠ 0) : rep i ∈ S :=
    Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩
  have hne (i : ι) (hi : i ∈ S) : f i ≠ 0 := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact hrel_nonzero (hqrep j).symm (Finset.mem_filter.mp hj).2
  have hfix (i : ι) (hi : i ∈ S) : rep i = i := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact congrArg Quotient.out (hqrep j)
  let g (i : ι) : Option S := if hi : f i ≠ 0 then some ⟨rep i, hmem i hi⟩ else none
  let c (i : ι) : K := if f i ≠ 0 then (hrep i).choose else 0
  have hg_some (i : ι) (b : S) : g i = some b ↔ f i ≠ 0 ∧ rep i = (b : ι) := by
    by_cases hi : f i ≠ 0 <;> simp [g, hi, Subtype.ext_iff]
  have hinactive {i : ι} (hi : g i = none) : f i = 0 ∧ c i = 0 := by
    have hz : f i = 0 := by
      by_contra hn
      simp [g, hn] at hi
    simp [c, hz]
  have hactive {i : ι} {b : S} (hi : g i = some b) : c i ≠ 0 ∧ f i = c i • f b := by
    obtain ⟨hn, hr⟩ := (hg_some i b).mp hi
    simpa only [c, ite_eq_left hn, hr] using (hrep i).choose_spec
  have hg_rep (b : S) : g b = some b := (hg_some b b).mpr ⟨hne b b.property, hfix b b.property⟩
  have hli : LinearIndependent K (fun b : S => f b) := by
    apply hind S hne
    intro i hi j hj hij h
    have hq : q i = q j := Quotient.sound h
    exact hij ((hfix i hi).symm.trans ((congrArg Quotient.out hq).trans (hfix j hj)))
  -- Regroup the total sum by the block labels and use independence of the representatives.
  have hsum_coeff : ∀ b : S, ∑ i ∈ blockIndices g b, c i = 0 := by
    refine Fintype.linearIndependent_iff.mp hli (fun b => ∑ i ∈ blockIndices g b, c i) ?_
    have hnone : ∑ i ∈ Finset.univ with g i = none, f i = 0 :=
      Finset.sum_eq_zero fun i hi => (hinactive (Finset.mem_filter.mp hi).2).1
    have hfiber := Finset.sum_fiberwise Finset.univ g f
    rw [Fintype.sum_option, hnone, zero_add, hsum] at hfiber
    calc
      (∑ b : S, (∑ i ∈ blockIndices g b, c i) • f b) =
          ∑ b : S, ∑ i ∈ blockIndices g b, f i := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun i hi => (hactive (mem_blockIndices.mp hi)).2.symm
      _ = 0 := hfiber
  refine ⟨⟨S, g, c, hinactive, hactive, hg_rep, hli, ?_, hsum_coeff, ?_⟩⟩
  · intro i j b hi
    obtain ⟨_, hri⟩ := (hg_some i b).mp hi
    rw [hg_some]
    constructor
    · rintro ⟨_, hrj⟩
      have heq : rep j = rep i := hrj.trans hri.symm
      exact Quotient.exact (Quotient.out_inj.mp heq : q j = q i)
    · intro h
      have hq : q j = q i := Quotient.sound h
      exact ⟨hrel_nonzero hq.symm ((hg_some i b).mp hi).1, (congrArg Quotient.out hq).trans hri⟩
  · intro b
    by_contra! hcard
    have hb : (b : ι) ∈ blockIndices g b := mem_blockIndices.mpr (hg_rep b)
    have heq : (∑ i ∈ blockIndices g b, c i) = c b :=
      Finset.sum_eq_single_of_mem (b : ι) hb fun i hi hne' =>
        (hne' (Finset.card_le_one_iff.mp hcard hi hb)).elim
    exact (hactive (hg_rep b)).1 (heq.symm.trans (hsum_coeff b))

end AbcDConjecture.Green
