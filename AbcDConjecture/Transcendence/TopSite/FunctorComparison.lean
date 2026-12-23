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
public import AbcDConjecture.Transcendence.Geom.AbelianSheaves
public import AbcDConjecture.Transcendence.TopSite.Coverage
public import AbcDConjecture.Transcendence.ToposInterop.ChartMaps
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! Direct and inverse images agree with those for sheaves on the corresponding topological spaces.
The site-functor comparison also describes inverse images at higher coefficient universes.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.TopSite

open CategoryTheory TopologicalSpace
open scoped ToposInterop

universe v

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

def model : (map f.hom).Models (Opens.map f) where
  sec _ := ⟨fun _ x => x, fun _ _ _ => trivial⟩
  bijective _ _ := Function.bijective_id
  natural _ _ _ := rfl

end AbcDConjecture.Transcendence.TopSite
