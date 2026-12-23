/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.JacobsonSpace

/-! # Proper closed subsets of a curve
-/

public section

namespace AbcDConjecture.Transcendence.MixedTate

open TopologicalSpace Set

variable {T : Type*} [TopologicalSpace T] [IrreducibleSpace T] [JacobsonSpace T]

/-- A proper closed subset of an irreducible noetherian Jacobson curve
is finite and consists entirely of closed points. -/
lemma finite_closed_curve [NoetherianSpace T] (hd : topologicalKrullDim T = 1)
    {F : Set T} (h : IsClosed F) (hne : F ≠ univ) :
    F.Finite ∧ F ⊆ closedPoints T := by
  have atom {Z : Set T} (hz : IsClosed Z) (hir : IsIrreducible Z)
      (hne : Z ≠ univ) : Z.Finite ∧ Z ⊆ closedPoints T := by
    obtain ⟨x, hx, c⟩ := nonempty_inter_closedPoints hir.nonempty hz.isLocallyClosed
    let a : IrreducibleCloseds T := ⟨Z, hir, hz⟩
    let b : IrreducibleCloseds T := ⟨{x}, isIrreducible_singleton, c⟩
    have m : IsMin a := by
      let c : IrreducibleCloseds T :=
        ⟨univ, (irreducibleSpace_def T).1 inferInstance, isClosed_univ⟩
      exact (Order.krullDim_le_one_iff.mp hd.le a).resolve_right fun mx =>
        hne (eq_univ_of_univ_subset (show c ≤ a from mx (subset_univ _)))
    have hz : Z ⊆ {x} := m (show b ≤ a from singleton_subset_iff.mpr hx)
    exact ⟨(finite_singleton x).subset hz, hz.trans (singleton_subset_iff.mpr c)⟩
  obtain ⟨s, hs, hz, hi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible h
  have pieces (Z) (hm : Z ∈ s) :=
    atom (hz Z hm) (hi Z hm) (fun e => hne <| eq_univ_of_univ_subset (e ▸ subset_sUnion_of_mem hm))
  exact ⟨hs.sUnion (fun _ hm => (pieces _ hm).1), sUnion_subset (fun _ hm => (pieces _ hm).2)⟩

end AbcDConjecture.Transcendence.MixedTate
