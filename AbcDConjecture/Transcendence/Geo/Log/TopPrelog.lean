/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Log.PrelogSh
public import AbcDConjecture.Transcendence.Geo.ModSh.Top
public import AbcDConjecture.Transcendence.Geo.TopSite.Basic
public import AbcDConjecture.Transcendence.Geo.TopSite.Reg
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Neighborhoods
import AbcDConjecture.Transcendence.Geo.TopSite.Local
import Mathlib.Topology.Sets.Opens

/-!
# Regular sections of topological prelog sheaves

Regularity of stalkwise sections is preserved by the structure map and by prelog
morphisms, and is reflected by injective structure maps. An eventual membership
criterion detects open families of submonoids.
-/

@[expose] public section

namespace AbcDConjecture.Transcendence.PrelogSh

open Filter Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : RingSh (TopSite X)} {B : RingSh (TopSite Y)}
variable {P : PrelogSh A} {Q : PrelogSh B}
variable {f : C(Y, X)} {a : RingSh.Map (TopSite.map f) A B}

/-- A stalkwise section of a prelog sheaf is regular at a point if it is locally a section. -/
abbrev RegAt (P : PrelogSh A) := P.sheets.RegAt

/-- A stalkwise section is regular on a set if it is regular at each point of the set. -/
abbrev RegOn (P : PrelogSh A) := P.sheets.RegOn

lemma raw_regAt {x : X} {m : P.Raw} (h : P.RegAt x m) : A.RegAt x (P.raw m) :=
  P.good.regAt h

lemma Map.regAt (φ : P.Map Q a) {y : Y} {m : P.Raw} (h : P.RegAt (f y) m) :
    Q.RegAt y (φ.rawMap m) :=
  φ.good.regAt (h.pull f)

lemma exists_regAt (P : PrelogSh A) {x : X} (m : P.M x) :
    ∃ s, P.RegAt x s ∧ s x = m :=
  P.sheets.exists_regAt m

lemma isOpenSub_of_eventually {S : ∀ x, Submonoid (A x)}
    (h : ∀ x s, A.RegAt x s → s x ∈ S x → ∀ᶠ y in 𝓝 x, s y ∈ S y) :
    IsOpenSub S := by
  intro x a ha
  obtain ⟨s, hs, rfl⟩ := A.exists_regAt a
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp (hs.eventually.and (h x s hs ha))
  let V : TopologicalSpace.Opens X := ⟨U, ho⟩
  have hreg : A.RegOn V s := fun _ hy => (hu hy).1
  exact ⟨V, ⟨hx⟩, _, hreg.good, rfl, fun _ hy => (hu hy.down).2⟩

end AbcDConjecture.Transcendence.PrelogSh
