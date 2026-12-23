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
public import AbcDConjecture.Transcendence.Geo.ModSh.TopMap
public import AbcDConjecture.Transcendence.Geo.QC.Defs
public import AbcDConjecture.Transcendence.Geo.QC.Finite
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
public import AbcDConjecture.Transcendence.Geo.TopSite.Basic
public import AbcDConjecture.Transcendence.ModSh.Comparison
public import AbcDConjecture.Transcendence.QC.Presentations
public import AbcDConjecture.Transcendence.RingSh.Restriction
public import AbcDConjecture.Transcendence.RingSh.SchemeModules
public import AbcDConjecture.Transcendence.ToposInterop.AbelianSheaves
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Sets.Opens
import AbcDConjecture.Transcendence.Geo.ModSh.Sections
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.Tactic.Choose
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Sets.OpenCover

/-!
# Comparison of quasi-coherent sheaves and vector bundles

The equivalence `RingSh.Realization.modEquivalence` identifies the concrete and categorical
conditions of quasi-coherence, finite type and finite presentation. A concrete vector bundle
corresponds to a finitely presented locally free sheaf.

We spell out the specialization to the equivalence for a scheme.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory Limits SheafOfModules

namespace QC.Bridge

open scoped RingSh.Realization ToposInterop

universe u
variable {X : Type} [TopologicalSpace X] {R : RingSh.{0, u} (TopSite X)}
variable {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
variable (e : RingSh.Realization R R')
variable {M : ModSh.{0, u, u} R} {M' : SheafOfModules.{u} R'} (i : e.modFunctor.obj M ≅ M')

variable (U : Opens X) (I J : Type u)

/-- The corresponding identification on the open. -/
def onIso : (e.overEquivalence U).functor.obj (M.onSet U) ≅ M'.over U :=
  e.overIso U M ≪≫ (overFunctor R' U).mapIso i

lemma freeOn_iso_iff :
    M.FreeOn U I ↔ Nonempty (((R.free I).onSet U) ≅ M.onSet U) := by
  constructor
  · rintro ⟨g, hg, s⟩
    exact ⟨(ModSh.Equiv.ofBijective hg.onSet (fun x => s _ x.2)).toIso⟩
  · rintro ⟨g⟩
    obtain ⟨f, hf, a⟩ := ModSh.Hom.exists_extend g.hom U.isOpen
    refine ⟨f, hf, fun x hx => (funext (a ⟨x, hx⟩)).symm ▸ ?_⟩
    exact (ModSh.isIso_iff_bijective g.hom).mp g.isIso_hom ⟨x, hx⟩

include i

end QC.Bridge
end AbcDConjecture.Transcendence

