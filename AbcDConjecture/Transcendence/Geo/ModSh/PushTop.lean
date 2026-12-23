/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.ModSh.Push
public import AbcDConjecture.Transcendence.Geo.ModSh.IsPushTop
public import AbcDConjecture.Transcendence.Geo.ModSh.TopMap

/-! # Topological pushforward tests for rings and modules -/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

open Function Topology TopologicalSpace Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
  {M : ModSh R} {N : ModSh S}
  {f : C(X, Y)}
  {φ : RingSh.Map (TopSite.map f) S R}
  {u : ModSh.Map φ N M}

namespace ModSh.Map

lemma isPush_iff_app :
    u.IsPush ↔ ∀ V, Bijective (u.app V) :=
  Geom.isPush_iff_topSec (u := u.toSheets)

lemma IsPush.bijective_app (h : u.IsPush) (V : Opens Y) :
    Bijective (u.app V) := isPush_iff_app.mp h V

lemma IsPush.bijective_of_isInducing (h : u.IsPush) (hf : IsInducing f) (x : X) :
    Bijective (u x) :=
  h.toSheets.bijective_of_isInducing hf x

lemma isPush_iff_closed (hf : IsInducing f) (hc : IsClosed (Set.range f)) :
    u.IsPush ↔ (∀ x, Bijective (u x)) ∧ ∀ y ∉ Set.range f, Subsingleton (N y) :=
  Geom.isPush_iff_closed_of_nonempty (u := u.toSheets) hf hc

lemma isPush_iff_isClosedEmbedding (hf : IsClosedEmbedding f) :
    u.IsPush ↔ (∀ x, Bijective (u x)) ∧ ∀ y ∉ Set.range f, Subsingleton (N y) :=
  isPush_iff_closed hf.isInducing hf.isClosed_range

end ModSh.Map

/-! ## Testing on a basis -/

end AbcDConjecture.Transcendence
