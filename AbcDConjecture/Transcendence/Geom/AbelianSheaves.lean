/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Topos.AbMaps
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.Geom
public import AbcDConjecture.Transcendence.Geo.Topos.Push
public import AbcDConjecture.Transcendence.Geo.Topos.SkySplit
public import AbcDConjecture.Transcendence.Site.Points
public import AbcDConjecture.Transcendence.ToposInterop.AbelianSheaves
public import AbcDConjecture.Transcendence.ToposInterop.ExactStalks
public import AbcDConjecture.Transcendence.ToposInterop.Sheaves
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Geometric morphisms and abelian sheaves

Each `Geom` witness gives a geometric morphism, an adjunction with left-exact left adjoint. It also
induces an adjunction on sheaves of abelian groups. The equivalence with sheaves on the chart site
identifies the resulting morphism of Grothendieck topoi.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Geom

open CategoryTheory Limits
open scoped ToposInterop

universe u v w

variable {S : Site.{u}} {T : Site.{v}} (f : Geom S T)

@[implicit_reducible]
def pullFunctor : Sh.{v,w} T ⥤ Sh.{u,w} S where
  obj := f.pullSh
  map := f.pullHom
  map_id _ := rfl
  map_comp _ _ := rfl

@[implicit_reducible]
def pullAbFunctor : AbSh.{v,w} T ⥤ AbSh.{u,w} S where
  obj := f.pullAb
  map := f.pullAbHom
  map_id _ := rfl
  map_comp _ _ := rfl

instance : f.pullAbFunctor.Additive where
  map_add := rfl

lemma counit_pushAbHom {A : AbSh S} {B : AbSh S} (a : A.Hom B) (p : S.pt) (x) :
    (f.counitAb B).app p ((f.pushAbHom a).app (f p) x) =
      a.app p ((f.counitAb A).app p x) :=
  f.counit_pushHom (a := A.sheets) (b := B.sheets) ⟨_,a.map⟩ x

@[implicit_reducible]
def pushAbFunctor : AbSh.{u,w} S ⥤ AbSh.{v,max u v w} T where
  obj := f.pushAb
  map := f.pushAbHom
  map_id _ := f.pushAb_ext fun p x => f.counit_pushAbHom _ p x
  map_comp a b := f.pushAb_ext fun p x =>
    (f.counit_pushAbHom _ p x).trans ((f.counit_pushAbHom b p _).trans
      (congrArg (b.app p) (f.counit_pushAbHom a p x))).symm

instance : f.pushAbFunctor.Additive where
  map_add {A B} a b := f.pushAb_ext fun p x => by
    let ε : (f.pushAb B).stalk (f p) →+ B.stalk p := (f.counitAb B).app p
    exact (f.counit_pushAbHom (a + b) p x).trans <|
      (congrArg₂ (· + ·) (f.counit_pushAbHom a p x) (f.counit_pushAbHom b p x)).symm.trans <|
        (map_add ε ((f.pushAbHom a).app (f p) x) ((f.pushAbHom b).app (f p) x)).symm

instance : PreservesFiniteLimits (pullFunctor.{u,v,w} f) :=
  ToposInterop.checkLeftExact (Sh.jointIso_stalkFunctor.{u,w} S) _ (fun p => by
    change PreservesFiniteLimits (Sh.stalkFunctor (f p)); infer_instance)

instance : PreservesFiniteColimits (pullFunctor.{u,v,w} f) :=
  ToposInterop.checkRightExact (Sh.jointIso_stalkFunctor.{u,w} S) _ (fun p => by
    change PreservesFiniteColimits (Sh.stalkFunctor (f p)); infer_instance)

instance : PreservesFiniteLimits (pullAbFunctor.{u,v,w} f) :=
  ToposInterop.checkLeftExact (AbSh.jointIso_stalkFunctor.{u,w} S) _ (fun p => by
    change PreservesFiniteLimits (AbSh.stalkFunctor (f p)); infer_instance)

instance : PreservesFiniteColimits (pullAbFunctor.{u,v,w} f) :=
  ToposInterop.checkRightExact (AbSh.jointIso_stalkFunctor.{u,w} S) _ (fun p => by
    change PreservesFiniteColimits (AbSh.stalkFunctor (f p)); infer_instance)

end AbcDConjecture.Transcendence.Geom
