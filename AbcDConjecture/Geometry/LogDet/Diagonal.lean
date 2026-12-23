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
public import AbcDConjecture.Geometry.LogDet.Relation
import all AbcDConjecture.Arithmetic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Ring.Defs
import Mathlib.Basic.IsEmpty.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # The diagonal stabilizer of a relation space -/

public section

open scoped BigOperators

namespace AbcDConjecture.LogDet

/-- A diagonal action that preserves all constant relations is scalar if no proper subsum
of the given zero sum vanishes. -/
theorem diagonal_constant {k J M : Type*} [Field k]
    [Fintype J] [AddCommGroup M] [Module k M] (x : J → M) (hs : ∑ i, x i = 0)
    (hsub : NoVanishingSubsum Finset.univ x) (b : J → k)
    (h : ∀ c ∈ relations k x, (fun i ↦ b i * c i) ∈ relations k x) :
    ∃ a : k, ∀ i, b i = a := by
  classical
  rcases isEmpty_or_nonempty J with hJ | ⟨⟨j⟩⟩
  · exact ⟨0, fun i ↦ (hJ.false i).elim⟩
  have mem_rel (c : J → k) : c ∈ relations k x ↔ ∑ i, c i • x i = 0 := by
    rw [relations, LinearMap.mem_ker, Fintype.linearCombination_apply]
  -- Every finite product of the normalized linear factors is a relation.
  let c (s : Finset k) (i : J) : k := ∏ w ∈ s, (b i - w) / (b j - w)
  have hprod (s : Finset k) : c s ∈ relations k x := by
    induction s using Finset.induction_on with
    | empty => simpa only [mem_rel, c, Finset.prod_empty, one_smul] using hs
    | @insert w s hw ih =>
        have hd := (relations k x).sub_mem (h _ ih) ((relations k x).smul_mem w ih)
        have heq : c (insert w s) = (b j - w)⁻¹ • ((fun i ↦ b i * c s i) - w • c s) := by
          funext i
          change (∏ z ∈ insert w s, (b i - z) / (b j - z)) =
            (b j - w)⁻¹ * (b i * c s i - w * c s i)
          rw [Finset.prod_insert hw, ← sub_mul, div_eq_inv_mul, mul_assoc]
        rw [heq]
        exact (relations k x).smul_mem _ hd
  -- Taking one factor for each other value gives the indicator of the fiber of `b j`.
  let s := (Finset.univ.image b).erase (b j)
  have hindicator : c s = fun i ↦ if b i = b j then 1 else 0 := by
    funext i
    change (∏ w ∈ s, (b i - w) / (b j - w)) = if b i = b j then 1 else 0
    by_cases hi : b i = b j
    · rw [ite_eq_left hi]
      apply Finset.prod_eq_one
      intro w hw
      rw [hi, div_self (sub_ne_zero.mpr (Finset.ne_of_mem_erase hw).symm)]
    · rw [ite_eq_right hi, Finset.prod_eq_zero_iff]
      exact ⟨b i, Finset.mem_erase_of_ne_of_mem hi (Finset.mem_image_of_mem b (Finset.mem_univ i)),
        by rw [sub_self, zero_div]⟩
  have hc := hprod s
  rw [hindicator] at hc
  have hsum : ∑ i ∈ Finset.univ.filter (fun i ↦ b i = b j), x i = 0 := by
    rw [Finset.sum_filter]
    simpa only [ite_smul, one_smul, zero_smul] using (mem_rel _).mp hc
  refine ⟨b j, fun i ↦ ?_⟩
  by_contra hi
  exact hsub _ ⟨j, by simp⟩ (Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ i, hi⟩) hsum

end AbcDConjecture.LogDet
