/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Logic.Equiv.Defs

/-! # Deleting a term from a full-span relation for Proposition 6.1 -/

public section

namespace AbcDConjecture.Extended.Granville

/-- Discarding the first term in any ordering of a maximal-rank zero sum gives a basis, as needed
for Proposition 6.1. -/
theorem independent_omit {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] {n : ℕ} (x : Fin (n + 1) → V) (hs : ∑ i, x i = 0)
    (hd : Module.finrank k (Submodule.span k (Set.range x)) = n)
    (e : Equiv.Perm (Fin (n + 1))) :
    LinearIndependent k (fun j : Fin n ↦ x (e j.succ)) ∧
      Submodule.span k (Set.range (fun j : Fin n ↦ x (e j.succ))) =
        Submodule.span k (Set.range x) := by
  let y : Fin n → V := fun j ↦ x (e j.succ)
  have hmem (j : Fin n) : y j ∈ Submodule.span k (Set.range y) :=
    Submodule.subset_span (Set.mem_range_self j)
  have hsum : x (e 0) + ∑ j, y j = 0 := by
    simpa only [Fin.sum_univ_succ, y] using (Equiv.sum_comp e x).trans hs
  have hzero : x (e 0) ∈ Submodule.span k (Set.range y) := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ ↦ hmem j)
  have hspan : Submodule.span k (Set.range y) = Submodule.span k (Set.range x) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact Set.mem_range_self (e j.succ)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := e.surjective i
      exact Fin.cases (motive := fun i ↦ x (e i) ∈ Submodule.span k (Set.range y)) hzero hmem j
  refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_, hspan⟩
  change Fintype.card (Fin n) = Module.finrank k (Submodule.span k (Set.range y))
  rw [Fintype.card_fin, hspan, hd]

end AbcDConjecture.Extended.Granville
