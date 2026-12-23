/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.ModSh.BC
public import AbcDConjecture.Transcendence.Geo.ModSh.Defs
public import AbcDConjecture.Transcendence.Geo.ModSh.Map
public import AbcDConjecture.Transcendence.Geo.ModSh.Pull
public import AbcDConjecture.Transcendence.Geo.ModSh.Push
public import AbcDConjecture.Transcendence.Geo.ModSh.Sections
public import AbcDConjecture.Transcendence.Geo.ModSh.TopMap
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
public import AbcDConjecture.Transcendence.ModSh.Comparison
public import AbcDConjecture.Transcendence.RingSh.DirectImage
public import AbcDConjecture.Transcendence.RingSh.SchemeModules
public import AbcDConjecture.Transcendence.TopSite.FunctorComparison
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Logic.Function.Defs
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Logic.Equiv.Defs

/-!
# Direct and inverse images of scheme modules

`SchemeModules` compares concrete and categorical module sheaves on a scheme. The equivalence is
compatible with direct image, inverse image and restriction. Concrete module maps over a scheme
morphism correspond to either adjoint form of a categorical module map, compatibly with identities
and composition.
-/

@[expose] public noncomputable section

open AbcDConjecture AbcDConjecture.Transcendence CategoryTheory _root_.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry.Scheme (𝒪)
open scoped RingSh.Realization

variable {X Y Z : _root_.AlgebraicGeometry.Scheme.{0}}

local instance (f : X ⟶ Y) : (SheafOfModules.pushforward.{0} f.toRingCatSheafHom).IsRightAdjoint :=
  (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint

namespace AbcDConjecture.AlgebraicGeometry.Scheme.Hom

open _root_.AlgebraicGeometry.Scheme.Modules

variable (f : X ⟶ Y)

/-- Realization identifies the concrete structure sheaf map with the categorical one. -/
theorem map𝒪_compatible : X.ringRealization.Compatible Y.ringRealization
    (TopSite.model f.base) f.map𝒪 f.toRingCatSheafHom :=
  f.secEquiv_app

/-- Realization commutes with pushforward of modules. -/
def modPushIso :
    f.map𝒪.pushFunctor ⋙ Y.modFunctor ≅ X.modFunctor ⋙ pushforward f :=
  f.map𝒪_compatible.pushIso

end AbcDConjecture.AlgebraicGeometry.Scheme.Hom

namespace AbcDConjecture.Transcendence.ModSh.Map

open _root_.AlgebraicGeometry.Scheme.Modules

variable {f : X ⟶ Y} {g : Y ⟶ Z}
  {M M' : ModSh.{0, 0, 0} (𝒪 X)} {N N' : ModSh.{0, 0, 0} (𝒪 Y)} {P : ModSh.{0, 0, 0} (𝒪 Z)}
  (u : Map f.map𝒪 N M) (v : Map g.map𝒪 P N)

/-- The arrow from the realized module on `Y` to the pushforward of the realized module on `X`. -/
def schemePushArrow :
    Y.modFunctor.obj N ⟶ (pushforward f).obj (X.modFunctor.obj M) :=
  f.map𝒪_compatible.pushArrow u

lemma schemePushArrow_sec (U : Y.Opens) s :
    X.modSec M (f ⁻¹ᵁ U) (u.schemePushArrow.app U s) =
      u.app U (Y.modSec N U s) := rfl

/-- The arrow from the pullback of the realized module on `Y` to the realized module on `X`,
adjoint to `schemePushArrow`. -/
def schemePullArrow :
    (pullback f).obj (Y.modFunctor.obj N) ⟶ X.modFunctor.obj M :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm u.schemePushArrow

lemma homEquiv_schemePullArrow :
    (pullbackPushforwardAdjunction f).homEquiv _ _ u.schemePullArrow = u.schemePushArrow :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).apply_symm_apply _

lemma isIso_schemePullArrow : IsIso u.schemePullArrow ↔ u.IsBC :=
  f.map𝒪_compatible.isIso_pullArrow u

variable {Y' : Scheme.{0}} {f' : X ⟶ Y'} {g' : Y' ⟶ Z}
  {N'' : ModSh.{0, 0, 0} (𝒪 Y')}

end AbcDConjecture.Transcendence.ModSh.Map
