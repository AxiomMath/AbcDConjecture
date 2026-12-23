/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.ModSh.Map
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.RingHom

/-!
# Restriction of scalars for modules on a site

`σ.restrictMod M` is the restriction of scalars of `M` along
a ring map `σ`. We deliberately use ordinary (`semireducible`)
transparency: different module structures might be placed on the
same underlying sheaf. There is an explicit (identity on stalks)
semilinear map `σ.restrictMap M` to the original module.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Transcendence

variable {X : Site} {Y : Site} {f : Geom X Y}
  {R R' : RingSh X} {S S' : RingSh Y}

namespace RingSh.Hom

variable (σ : R'.Hom R) (M : ModSh R)

/-- Restriction of scalars. -/
def restrictMod : ModSh R' where
  stalk := M
  instModule p := Module.compHom (M p) (σ p)
  sheets := M.sheets
  good_zero := M.good_zero
  good_add := M.good_add
  good_neg := M.good_neg
  good_smul h h' := M.good_smul (σ.good h) h'

def restrictStalk (p : X.pt) : σ.restrictMod M p ≃+ M p :=
  AddEquiv.refl _

variable {M} {M' : ModSh R}

def restrictModHom (u : M.Hom M') :
    (σ.restrictMod M).Hom (σ.restrictMod M') where
  stalk p := {
    toFun := u p
    map_add' := map_add (u p)
    map_smul' := fun r x ↦ map_smul (u p) (σ p r) (σ.restrictStalk M p x) }
  good := u.good

@[simp] lemma restrictStalk_restrictModHom (u : M.Hom M') (p : X.pt)
    (x : σ.restrictMod M p) :
    σ.restrictStalk M' p (σ.restrictModHom u p x) = u p (σ.restrictStalk M p x) := rfl

end RingSh.Hom

namespace ModSh.Map

variable {φ : RingSh.Map f S R} {M : ModSh R} {N : ModSh S}

abbrev toSheets (u : Map φ N M) : (f.pullSheets N.sheets).Hom M.sheets :=
  ⟨_, u.good⟩

end ModSh.Map

namespace RingSh.Map

abbrev toSheets (φ : Map f S R) : (f.pullSheets S.sheets).Hom R.sheets :=
  ⟨_, φ.good⟩

/-- A ring map as module map. -/
def toMod (φ : Map f S R) : ModSh.Map φ S.self R.self where
  stalk p := (φ p).toSemilinearMap
  good := φ.good

end RingSh.Map

end AbcDConjecture.Transcendence
