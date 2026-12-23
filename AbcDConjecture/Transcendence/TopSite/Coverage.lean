/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.TopSite.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.ToposInterop.AbelianSheaves
public import AbcDConjecture.Transcendence.ToposInterop.Sheaves
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Sheaves.Sheaf

/-!
# Coverage of a topological site

The coverage defined by the classical points of `TopSite X` agrees with the
usual open-cover topology. The site comparison therefore gives equivalences
with ordinary sheaves of sets and of abelian groups on `X`.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.TopSite
open CategoryTheory
open scoped ToposInterop

universe v

theorem topology_eq (X : Type) [TopologicalSpace X] :
    (TopSite X).topology = Opens.grothendieckTopology X := by
  ext U R
  rw [(TopSite X).mem_topology_iff, Opens.mem_grothendieckTopology]
  constructor
  · intro h x hx
    obtain ⟨V, y, f, _, hf⟩ := h x ⟨hx⟩
    exact ⟨V, f, hf, y.down⟩
  · intro h x hx
    obtain ⟨V, f, hf, hx'⟩ := h x hx.down
    exact ⟨V, ⟨hx'⟩, f, rfl, hf⟩

variable (X : TopCat.{0})

end AbcDConjecture.Transcendence.TopSite
