/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Topos.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.CxSh
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.Geom
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Group.InjSurj

/-!
# Maps and sections of abelian sheaves

Morphisms of sheaves of abelian groups induce additive maps on chart sections compatible with
restriction. An arrow records both the geometric map and the sheaf morphism over it.
-/

@[expose] public section

namespace AbcDConjecture.Transcendence

variable {S : Site} {T : Site} {R : Site} {Q : Site}

namespace AbSh

namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S} {D : AbSh S}

lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

def id (A : AbSh S) : A.Hom A :=
  ⟨fun _ => .id _, .id _⟩

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  ⟨fun p => (g.app p).comp (f.app p), g.map.comp f.map⟩

@[simp] lemma id_app (p : S.pt) : (id A).app p = .id _ := rfl

@[simp] lemma comp_app (g : B.Hom C) (f : A.Hom B) (p : S.pt) :
    (g.comp f).app p = (g.app p).comp (f.app p) := rfl

@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl
lemma comp_assoc (h : C.Hom D) (g : B.Hom C) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

instance : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ _ => Sheets.good_zero _ _⟩⟩

instance : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ hs => (f.map hs).add (g.map hs)⟩⟩

instance : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun _ _ hs => (f.map hs).neg⟩⟩

instance : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ hs => (f.map hs).sub (g.map hs)⟩⟩

instance : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ hs => (f.map hs).nsmul n⟩⟩

instance : SMul ℤ (A.Hom B) :=
  ⟨fun z f => ⟨z • f.app, fun _ _ hs => (f.map hs).zsmul z⟩⟩

instance : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup app app_injective
    rfl (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

@[simp] lemma zero_app : (0 : A.Hom B).app = 0 := rfl
@[simp] lemma add_app (f g : A.Hom B) : (f + g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : A.Hom B) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : A.Hom B) : (f - g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : A.Hom B) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : A.Hom B) : (z • f).app = z • f.app := rfl

end Hom

/-- An additive map from the inverse image of an abelian sheaf along a geometric map. -/
structure Arrow (A : AbSh T) (B : AbSh S) where
  base : Geom S T
  app (p : S.pt) : A.stalk (base p) →+ B.stalk p
  map : (base.pullSheets A.sheets).Map B.sheets (fun p => app p)

@[implicit_reducible]
def Hom.arrow {A : AbSh S} {B : AbSh S} (u : A.Hom B) : A.Arrow B where
  base := .id _
  app := u.app
  map := by rw [Geom.pull_id]; exact u.map

namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R} {D : AbSh Q}

lemma ext {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p, HEq (f.app p) (g.app p)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => eq_of_heq (ha p)
  rfl

@[implicit_reducible]
def ofHom (f : Geom S T) (u : (f.pullAb A).Hom B) : A.Arrow B :=
  ⟨f, u.app, u.map⟩

def hom (u : A.Arrow B) : (u.base.pullAb A).Hom B :=
  ⟨u.app, u.map⟩

@[implicit_reducible]
def id (A : AbSh T) : A.Arrow A := (Hom.id A).arrow

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  base := u.base.comp v.base
  app p := (v.app p).comp (u.app (v.base p))
  map := u.map.pull_trans v.map

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  ext (Geom.comp_id _) fun _ => .refl _

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  ext (Geom.id_comp _) fun _ => .refl _

end Arrow

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

def Hom.const (S : Site) (u : X →+ Y) : (AbSh.const S X).Hom (AbSh.const S Y) :=
  ⟨fun _ => u, Sheets.map_const S u⟩

@[implicit_reducible]
def Arrow.const (f : Geom S T) (u : X →+ Y) : (AbSh.const T X).Arrow (AbSh.const S Y) where
  base := f
  app _ := u
  map := show (f.pullSheets (.const T X)).Map _ _ from
    (f.pull_const X).symm ▸ Sheets.map_const S u

end AbSh

def Geom.pullAbHom (f : Geom S T) {A : AbSh T} {B : AbSh T} (u : A.Hom B) :
    (f.pullAb A).Hom (f.pullAb B) :=
  ⟨fun p => u.app (f p), f.pull_map u.map⟩

namespace AbSh

/-! ## Sections and restriction maps -/

variable {U : Sh S} {V : Sh T} {W : Sh R} {U' : Sh S} {U'' : Sh S}
variable {A : AbSh S} {B : AbSh T} {C : AbSh R} {A' : AbSh S} {A'' : AbSh S}

/-- Sections of an abelian sheaf over a sheaf of sets. -/
abbrev SectionsOn (A : AbSh S) (U : Sh S) := U.sheets.Hom A.sheets

lemma sectionsOn_ext {s t : A.SectionsOn U} (h : ∀ p x, s p x = t p x) : s = t :=
  Sheets.Hom.ext (funext fun p => funext (h p))

namespace Arrow

def onSection (f : A.Arrow B) (k : Sh.Piece f.base U V) :
    A.SectionsOn U →+ B.SectionsOn V where
  toFun s := ⟨fun p x => f.app p (s _ (k.app p x)),
    f.map.comp ((f.base.pull_map s.map).comp k.map)⟩
  map_zero' := sectionsOn_ext fun _ _ => map_zero _
  map_add' _ _ := sectionsOn_ext fun _ _ => map_add ..

lemma onSection_apply (f : A.Arrow B) (k : Sh.Piece f.base U V) (s p x) :
    f.onSection k s p x = f.app p (s _ (k.app p x)) := rfl

@[simp] lemma id_onSection :
    (id A).onSection (.id U) = .id _ := rfl

lemma onSection_congr {f f' : A.Arrow B} {k : Sh.Piece f.base U V}
    {k' : Sh.Piece f'.base U V} (h : f = f')
    (hk : ∀ p (e : f.base p = f'.base p) x, e ▸ k.app p x = k'.app p x) :
    f.onSection k = f'.onSection k' := by
  cases h
  refine AddMonoidHom.ext fun s => sectionsOn_ext fun p x => ?_
  rw [onSection_apply, onSection_apply, ← hk p rfl]

end Arrow

def res (A : AbSh S) (k : U'.Hom U) : A.SectionsOn U →+ A.SectionsOn U' :=
  (Arrow.id A).onSection (.ofHom k)

@[simp] lemma res_id : A.res (U.sheets.id) = .id _ := rfl

namespace Hom

def onSection (f : A.Hom A') (U : Sh S) :
    A.SectionsOn U →+ A'.SectionsOn U :=
  f.arrow.onSection (.id U)

@[simp] lemma id_onSection (U : Sh S) :
    (id A).onSection U = .id _ := rfl

lemma comp_onSection (g : A'.Hom A'') (f : A.Hom A') (U : Sh S) :
    (g.comp f).onSection U = (g.onSection U).comp (f.onSection U) := rfl

@[simp] lemma zero_onSection (U : Sh S) : (0 : A.Hom A').onSection U = 0 := rfl

end Hom
end AbSh
end AbcDConjecture.Transcendence
