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
public import Mathlib.LinearAlgebra.Dimension.Finrank
import all AbcDConjecture.Arithmetic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Defs

/-! # Dimension of the constant relation space -/

public section

open scoped BigOperators

namespace AbcDConjecture.LogDet

/-- Rank-nullity identifies the space of relations; in full span the unique relation
up to a scalar is the sum of all the entries. -/
theorem relation_rank (k : Type*) {M J : Type*} [Field k]
    [AddCommGroup M] [Module k M] [Fintype J] (x : J → M) :
    Module.finrank k (relations k x) + Module.finrank k (Submodule.span k (Set.range x)) =
        Fintype.card J ∧
      (Nonempty J → ∑ i, x i = 0 →
        Module.finrank k (Submodule.span k (Set.range x)) = Fintype.card J - 1 →
        (∀ c ∈ relations k x, ∃ b, ∀ j, c j = b) ∧ NoVanishingSubsum Finset.univ x) := by
  classical
  have hRank : Module.finrank k (relations k x) +
      Module.finrank k (Submodule.span k (Set.range x)) = Fintype.card J := by
    rw [relations, Nat.add_comm, ← Fintype.range_linearCombination,
      LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]
  refine ⟨hRank, ?_⟩
  intro hJ hsum hdim
  have hcard : 1 ≤ Fintype.card J := Fintype.card_pos_iff.mpr hJ
  have hker : Module.finrank k (relations k x) = 1 := by
    rw [Nat.add_comm, hdim] at hRank
    exact Nat.add_left_cancel (hRank.trans (Nat.sub_add_cancel hcard).symm)
  have hone : (fun _ : J => (1 : k)) ∈ relations k x := by
    rw [relations, LinearMap.mem_ker, Fintype.linearCombination_apply]
    simpa only [one_smul] using hsum
  have hone_ne : (fun _ : J => (1 : k)) ≠ 0 := by
    obtain ⟨j⟩ := hJ
    intro heq
    exact one_ne_zero (congrFun heq j)
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hker hone hone_ne
  have hconstant : ∀ c ∈ relations k x, ∃ b, ∀ j, c j = b := by
    intro c hc
    rw [hspan] at hc
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hc
    refine ⟨b, fun j => ?_⟩
    have hj := congrFun hb j
    change b * 1 = c j at hj
    simpa only [mul_one] using hj.symm
  refine ⟨hconstant, ?_⟩
  intro I hI hproper hzero
  let c : J → k := fun j => if j ∈ I then 1 else 0
  have hc : c ∈ relations k x := by
    rw [relations, LinearMap.mem_ker, Fintype.linearCombination_apply]
    simpa only [c, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem_eq] using hzero
  obtain ⟨b, hb⟩ := hconstant c hc
  obtain ⟨i, hi⟩ := hI
  obtain ⟨j, _, hj⟩ := Finset.exists_of_ssubset hproper
  have h1 : (1 : k) = b := by simpa only [c, ite_eq_left hi] using hb i
  have h0 : (0 : k) = b := by simpa only [c, ite_eq_right hj] using hb j
  exact one_ne_zero (h1.trans h0.symm)

end AbcDConjecture.LogDet
