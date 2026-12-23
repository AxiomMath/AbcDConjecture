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
public import AbcDConjecture.Transcendence.Geo.ModSh.Sections
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.ModSh.Comparison
public import AbcDConjecture.Transcendence.Sheets.Stalks
public import AbcDConjecture.Transcendence.TopSite.Coverage
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Topology.Sheaves.Stalks
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Module sheaves on a scheme

Realization of the structure sheaf `𝒪 X` identifies the concrete and categorical sheaves of rings
and modules on `X`. It preserves sections and stalks, restriction maps, and the unit module.
-/

@[expose] public noncomputable section

open AbcDConjecture AbcDConjecture.Transcendence CategoryTheory _root_.AlgebraicGeometry
open scoped RingSh.Realization

namespace AbcDConjecture.AlgebraicGeometry.Scheme

variable (X : _root_.AlgebraicGeometry.Scheme.{0})

/-- The comparison between the two presentations of the structure sheaf. -/
@[implicit_reducible]
def ringRealization : RingSh.Realization (𝒪 X) X.ringCatSheaf where
  topology_eq := TopSite.topology_eq X
  app := X.secEquiv
  naturality := X.secEquiv_res

/-- Equivalence between the concrete and categorical sheaves of modules on a scheme. -/
@[implicit_reducible]
def modEquivalence : ModSh.{0, 0, 0} (𝒪 X) ≌ X.Modules :=
  X.ringRealization.modEquivalence

/-- The categorical realization of a concrete module sheaf. -/
abbrev modFunctor := X.modEquivalence.functor

/-- The structure module realizes to the unit sheaf of modules. -/
def modUnitIso :
    X.modFunctor.obj (𝒪 X).self ≅ SheafOfModules.unit X.ringCatSheaf :=
  X.ringRealization.unitIso

variable (M : ModSh.{0, 0, 0} (𝒪 X))

/-- Sections comparison. -/
def modSec (U : X.Opens) : Γ(X.modFunctor.obj M, U) ≃+ M.Sec U :=
  X.ringRealization.modSec M U

lemma modSec_smul (U : X.Opens) (r : Γ(X, U)) s :
    X.modSec M U (r • s) = X.secEquiv U r • X.modSec M U s := rfl

lemma modSec_res {U V : X.Opens} (i : V ⟶ U) s :
    X.modSec M V ((X.modFunctor.obj M).presheaf.map i.op s) =
      M.res i (X.modSec M U s) := rfl

end AbcDConjecture.AlgebraicGeometry.Scheme

namespace AbcDConjecture.Transcendence.RingSh.Realization

/-- The stalk action for the categorical realization of a module sheaf. -/
scoped instance {X : _root_.AlgebraicGeometry.Scheme.{0}} (M : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (M.presheaf.stalk x) :=
  let M' : PresheafOfModules (X.presheaf ⋙ forget₂ _ RingCat) := M.val
  inferInstanceAs (Module (X.presheaf.stalk x) ↑(TopCat.Presheaf.stalk M'.presheaf x))

end AbcDConjecture.Transcendence.RingSh.Realization

namespace AbcDConjecture.AlgebraicGeometry.Scheme

variable (X : _root_.AlgebraicGeometry.Scheme.{0}) (M : ModSh.{0, 0, 0} (𝒪 X))

/-- Stalks comparison. -/
def modStalk (x : X) : (X.modFunctor.obj M).presheaf.stalk x ≃ₗ[X.presheaf.stalk x] M x where
  toAddEquiv := X.ringRealization.topModStalk M x
  map_smul' r s := X.ringRealization.topModStalk_smul_comm
    (R' := X.sheaf) M x (fun y => y) (fun _ _ _ => rfl) r s

lemma modStalk_germ (U : X.Opens) (x : X) (hx : x ∈ U) s :
    X.modStalk M x ((X.modFunctor.obj M).presheaf.germ U x hx s) =
      X.modSec M U s x ⟨hx⟩ :=
  X.ringRealization.topModStalk_germ M U x hx s

variable {M} {N : ModSh.{0, 0, 0} (𝒪 X)}

lemma modSec_map (f : M.Hom N) (U : X.Opens) s :
    X.modSec N U ((X.modFunctor.map f).app U s) = f.sec U (X.modSec M U s) := rfl

lemma modStalk_map (f : M.Hom N) (x : X) s :
    X.modStalk N x ((TopCat.Presheaf.stalkFunctor _ x).map
      (X.modFunctor.map f).mapPresheaf s) = f x (X.modStalk M x s) :=
  AbSh.topStalk_map f.toAbSh x s

end AbcDConjecture.AlgebraicGeometry.Scheme
