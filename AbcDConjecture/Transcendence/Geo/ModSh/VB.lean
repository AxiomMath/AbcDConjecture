/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.ModSh.Defs
public import AbcDConjecture.Transcendence.Geo.ModSh.Pi
public import AbcDConjecture.Transcendence.Geo.ModSh.Tensor
public import AbcDConjecture.Transcendence.Geo.QC.Defs
public import AbcDConjecture.Transcendence.Geo.TopSite.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.SetTheory.Cardinal.Finite
import AbcDConjecture.Transcendence.Geo.ModSh.Sections
import AbcDConjecture.Transcendence.Geo.ModSh.Top
import AbcDConjecture.Transcendence.Geo.ModSh.TopAlgebra
import AbcDConjecture.Transcendence.Geo.QC.Finite
import AbcDConjecture.Transcendence.Geo.QC.Free
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Choose

/-!
# Vector bundles and rank

A vector bundle has rank `n` if it is locally free on `Fin n` at every point.
We compute the rank of products, tensor products and finite families of bundles.
-/

@[expose] public section

namespace AbcDConjecture.Transcendence.ModSh

open Filter Topology

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {x : X} {U : Set X}
  {ι κ : Type*} {a b : ℕ}

/-- Local freeness of rank `n` at every point. -/
def VBOfRank (M : ModSh R) (n : ℕ) : Prop :=
  ∀ x : X, M.FreeAt x (Fin n)

lemma FreeAt.reindex (h : M.FreeAt x ι) (e : ι ≃ κ) : M.FreeAt x κ := by
  obtain ⟨U, hx, hU⟩ := h
  exact ⟨U, hx, hU.reindex e⟩

namespace VBOfRank

lemma exists_basis (h : M.VBOfRank a) (x : X) : Nonempty (Module.Basis (Fin a) (R x) (M x)) :=
  (h x).exists_basis

lemma finrank (h : M.VBOfRank a) (x : X) [Nontrivial (R x)] :
    Module.finrank (R x) (M x) = a := by
  obtain ⟨b⟩ := h.exists_basis x
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

end VBOfRank

lemma vbOfRank_of_freeAt [Finite ι] (h : ∀ x, M.FreeAt x ι) (e : Nat.card ι = a) :
    M.VBOfRank a :=
  fun x ↦ (h x).reindex (Finite.equivFinOfCardEq e)

lemma FreeOn.prod (hM : M.FreeOn U ι) (hN : N.FreeOn U κ) :
    (M.prod N).FreeOn U (ι ⊕ κ) := by
  obtain ⟨s, hs, bs⟩ := freeOn_iff_basis.mp hM
  obtain ⟨t, ht, bt⟩ := freeOn_iff_basis.mp hN
  rw [freeOn_iff_basis]
  refine ⟨Sum.elim (fun i ↦ (M.inl N).rawMap (s i)) (fun j ↦ (M.inr N).rawMap (t j)),
    fun k ↦ ?_, fun x hx ↦ ?_⟩
  · cases k with
    | inl i => exact (M.inl N).regOn (hs i)
    | inr j => exact (M.inr N).regOn (ht j)
  · obtain ⟨b, hb⟩ := bs x hx
    obtain ⟨c, hc⟩ := bt x hx
    refine ⟨b.prod c, fun k ↦ ?_⟩
    rw [Module.Basis.prod_apply]
    cases k <;> simp [hb, hc]

lemma FreeAt.prod (hM : M.FreeAt x ι) (hN : N.FreeAt x κ) :
    (M.prod N).FreeAt x (ι ⊕ κ) := by
  obtain ⟨U, hu, h⟩ := hM
  obtain ⟨V, hv, k⟩ := hN
  exact ⟨_, inter_mem hu hv, (h.mono Set.inter_subset_left).prod (k.mono Set.inter_subset_right)⟩

lemma VBAt.prod (hM : M.VBAt x) (hN : N.VBAt x) : (M.prod N).VBAt x := by
  obtain ⟨ι, hι, h⟩ := hM
  obtain ⟨κ, hκ, k⟩ := hN
  exact (h.prod k).vbAt

lemma VB.prod (hM : M.VB) (hN : N.VB) : (M.prod N).VB :=
  fun x ↦ (hM x).prod (hN x)

lemma VBOfRank.prod (hM : M.VBOfRank a) (hN : N.VBOfRank b) :
    (M.prod N).VBOfRank (a + b) :=
  fun x ↦ ((hM x).prod (hN x)).reindex finSumFinEquiv

variable {L : ι → ModSh R} {J : ι → Type*}

lemma FreeOn.pi [Finite ι] (h : ∀ i, (L i).FreeOn U (J i)) :
    (ModSh.pi L).FreeOn U (Sigma J) := by
  classical
  let := Fintype.ofFinite ι
  choose s hs bs using fun i ↦ freeOn_iff_basis.mp (h i)
  rw [freeOn_iff_basis]
  refine ⟨_, fun k ↦ (single L k.1).regOn (hs k.1 k.2), fun x hx ↦ ?_⟩
  choose b hb using fun i ↦ bs i x hx
  exact ⟨Pi.basis b, fun k ↦ by rw [Pi.basis_apply, hb]; rfl⟩

lemma FreeAt.pi [Finite ι] (h : ∀ i, (L i).FreeAt x (J i)) :
    (ModSh.pi L).FreeAt x (Sigma J) := by
  choose U hu hU using h
  exact ⟨_, iInter_mem.mpr hu, FreeOn.pi fun i ↦ (hU i).mono (Set.iInter_subset U i)⟩

lemma VBAt.pi [Finite ι] (h : ∀ i, (L i).VBAt x) : (ModSh.pi L).VBAt x := by
  choose J hJ b using h
  exact (FreeAt.pi b).vbAt

lemma VB.pi [Finite ι] (h : ∀ i, (L i).VB) : (ModSh.pi L).VB :=
  fun x ↦ VBAt.pi fun i ↦ h i x

end AbcDConjecture.Transcendence.ModSh
