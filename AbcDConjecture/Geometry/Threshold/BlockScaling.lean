/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Defs

/-! # Independently scaling two vanishing blocks -/

open scoped BigOperators

namespace AbcDConjecture.Threshold

/-- The two block scalings parametrize a line whose coordinate boundary has two points. -/
public theorem block_scaling {ι k : Type*} [Fintype ι]
    [DecidableEq ι] [Field k] (I : Finset ι) (hI : I.Nonempty) (hIc : Iᶜ.Nonempty)
    (p : ι → k) (hp : ∀ i, p i ≠ 0) (hsI : ∑ i ∈ I, p i = 0) (hsIc : ∑ i ∈ Iᶜ, p i = 0)
    (s t : k) :
    let y := fun i ↦ (if i ∈ I then s else t) * p i
    ∑ i, y i = 0 ∧ (y = 0 ↔ s = 0 ∧ t = 0) ∧ ((∃ i, y i = 0) ↔ s * t = 0) := by
  intro y
  have hyI {i : ι} (hi : i ∈ I) : y i = s * p i := by simp only [y, ite_eq_left hi]
  have hyIc {i : ι} (hi : i ∉ I) : y i = t * p i := by simp only [y, ite_eq_right hi]
  have hz (i : ι) : y i = 0 ↔ (if i ∈ I then s else t) = 0 := by
    simp only [y, mul_eq_zero, hp i, or_false]
  obtain ⟨i, hi⟩ := hI
  obtain ⟨j, hj⟩ := hIc
  have hj' := Finset.mem_compl.mp hj
  refine ⟨?_, ?_, ?_⟩
  · calc
      ∑ i, y i = (∑ i ∈ I, y i) + ∑ i ∈ Iᶜ, y i := (I.sum_add_sum_compl y).symm
      _ = (∑ i ∈ I, s * p i) + ∑ i ∈ Iᶜ, t * p i := by
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ ha ↦ hyI ha)
          (Finset.sum_congr rfl fun _ ha ↦ hyIc (Finset.mem_compl.mp ha))
      _ = 0 := by simp only [← Finset.mul_sum, hsI, hsIc, mul_zero, add_zero]
  · constructor
    · intro h
      constructor
      · simpa only [ite_eq_left hi] using (hz i).mp (congrFun h i)
      · simpa only [ite_eq_right hj'] using (hz j).mp (congrFun h j)
    · rintro ⟨hs, ht⟩
      funext a
      change y a = 0
      exact (hz a).mpr (by simp [hs, ht])
  · rw [mul_eq_zero]
    constructor
    · rintro ⟨a, ha⟩
      by_cases h : a ∈ I
      · exact Or.inl (by simpa only [ite_eq_left h] using (hz a).mp ha)
      · exact Or.inr (by simpa only [ite_eq_right h] using (hz a).mp ha)
    · rintro (hs | ht)
      · exact ⟨i, (hz i).mpr (by simpa only [ite_eq_left hi] using hs)⟩
      · exact ⟨j, (hz j).mpr (by simpa only [ite_eq_right hj'] using ht)⟩

end AbcDConjecture.Threshold
