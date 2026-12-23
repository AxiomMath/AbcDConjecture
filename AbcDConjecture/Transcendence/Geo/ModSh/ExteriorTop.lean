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
public import AbcDConjecture.Transcendence.Geo.ModSh.Exterior
public import AbcDConjecture.Transcendence.Geo.ModSh.Top
public import AbcDConjecture.Transcendence.Geo.ModSh.TopAlgebra
public import AbcDConjecture.Transcendence.Geo.ModSh.VB
public import AbcDConjecture.Transcendence.Geo.QC.Defs
public import AbcDConjecture.Transcendence.Geo.TopSite.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import AbcDConjecture.Transcendence.Geo.QC.Finite
import AbcDConjecture.Transcendence.Geo.QC.Free
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Hom.PowersetCard
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.Order

/-!
# Exterior powers on ringed spaces

Wedges of regular sections are regular. Wedges of `n` distinct members of a local frame give a
local frame of the `n`th exterior power, so its rank is the corresponding binomial coefficient.
-/

@[expose] public section

namespace AbcDConjecture.Transcendence.ModSh

open exteriorPower (ιMulti)
open Set

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {x : X} {U : Set X} {n : ℕ}

lemma regAt_wedge (M : ModSh R) {v : Fin n → M.Raw}
    (hv : ∀ i, M.RegAt x (v i)) :
    (M.exterior n).RegAt x (fun y ↦ ιMulti (R y) n (fun i ↦ v i y)) :=
  (M.wedgeSh n).regAt hv

lemma regOn_wedge (M : ModSh R) {v : Fin n → M.Raw}
    (hv : ∀ i, M.RegOn U (v i)) :
    (M.exterior n).RegOn U (fun y ↦ ιMulti (R y) n (fun i ↦ v i y)) :=
  (M.wedgeSh n).regOn hv

variable {ι : Type*}

lemma FreeOn.exterior (h : M.FreeOn U ι) (n : ℕ) :
    (M.exterior n).FreeOn U (powersetCard ι n) := by
  let : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  obtain ⟨v, hv, b⟩ := freeOn_iff_basis.mp h
  refine freeOn_iff_basis.mpr ⟨_, fun s ↦ regOn_wedge M
    (fun i ↦ hv (powersetCard.ofFinEmbEquiv.symm s i)), fun y hy ↦ ?_⟩
  obtain ⟨c, hc⟩ := b y hy
  refine ⟨c.exteriorPower n, fun s ↦ ?_⟩
  simp [exteriorPower.basis_apply, exteriorPower.ιMulti_family, Function.comp_def, hc]

lemma FreeAt.exterior (h : M.FreeAt x ι) (n : ℕ) :
    (M.exterior n).FreeAt x (powersetCard ι n) := by
  obtain ⟨U, hu, h⟩ := h
  exact ⟨U, hu, h.exterior n⟩

lemma VBOfRank.exterior {a : ℕ} (h : M.VBOfRank a) (n : ℕ) :
    (M.exterior n).VBOfRank (a.choose n) :=
  vbOfRank_of_freeAt (fun x ↦ (h x).exterior n) (by rw [powersetCard.card, Nat.card_fin])

lemma VBOfRank.exterior_top (h : M.VBOfRank n) : (M.exterior n).VBOfRank 1 := by
  simpa using h.exterior n

end AbcDConjecture.Transcendence.ModSh
