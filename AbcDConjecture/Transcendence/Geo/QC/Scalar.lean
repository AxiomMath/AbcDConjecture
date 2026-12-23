/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Cx.Basic
public import AbcDConjecture.Transcendence.Geo.ModSh.Defs
public import AbcDConjecture.Transcendence.Geo.ModSh.Fallback
public import AbcDConjecture.Transcendence.Geo.ModSh.Map
public import AbcDConjecture.Transcendence.Geo.ModSh.Sections
public import AbcDConjecture.Transcendence.Geo.ModSh.TopMap
public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Point.Local
public import AbcDConjecture.Transcendence.Geo.QC.BaseChange
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Transcendence.Geo.Topos.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.CxSh
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.Geom
public import AbcDConjecture.Transcendence.Geo.Topos.Linear
public import AbcDConjecture.Transcendence.Geo.TopSite.Basic
public import AbcDConjecture.Transcendence.Geo.TopSite.Reg
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.Sheaves.Stalks

/-!
# Actions on sheaves and scalars

The underlying abelian sheaf `M.ab` of a module sheaf has a scalar action. A ring map
`A →+* R.Sections` restricts scalars to `A`, inducing compatible actions on sections. Scalar
compatibility for maps and pullbacks is expressed by `IsMap` and `IsPull`. For `f : X ⟶ Sp A`, the
action on sections and stalks arises from the coordinate map.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

open TopologicalSpace Filter Topology Function

variable {S T : Site}
variable {R : RingSh S} {P : RingSh T}
variable {A B : Type*} [CommRing A] [CommRing B]

/-! ### Scalars through global sections -/

namespace RingSh

variable {D : S.pt → Type*} {d : Sheets D}

section
variable (R)

/-- Evaluate global sections. -/
def evalSections (p : S.pt) : R.Sections →+* R p :=
  R.eval _ p ()

/-- Restrict global sections to an arbitrary sheet. -/
def toOver (d : Sheets D) : R.Sections →+* R.Over d :=
  R.pre { app := fun _ _ => (), map := fun _ _ _ => Sheets.global_const _ () _ }

def toSec (U : S.Obj) : R.Sections →+* R.Sec U := R.toOver _

end

/-- Construct a scalar map from stalkwise maps. -/
def intoSections (φ : ∀ p, A →+* R p)
    (hφ : ∀ a, R.sheets.Global (fun p => φ p a)) : A →+* R.Sections where
  toFun a := R.sheets.mkGlobal _ (hφ a)
  map_zero' := by ext; exact map_zero (φ _)
  map_one' := by ext; exact map_one (φ _)
  map_add' _ _ := by ext; exact map_add (φ _) _ _
  map_mul' _ _ := by ext; exact map_mul (φ _) _ _

namespace Map
variable {f : Geom T S}

/-- Compatibility with scalars. -/
def LiesOver (φ : RingSh.Map f R P) (σ : A →+* B)
    (α : A →+* R.Sections) (β : B →+* P.Sections) : Prop :=
  φ.sections.comp α = β.comp σ

variable {φ : RingSh.Map f R P} {σ : A →+* B} {α : A →+* R.Sections} {β : B →+* P.Sections}

lemma LiesOver.sections (h : φ.LiesOver σ α β) (a : A) :
    φ.sections (α a) = β (σ a) := DFunLike.congr_fun h a

lemma LiesOver.stalk (h : φ.LiesOver σ α β) (p : T.pt) (a : A) :
    φ p (α a (f p) ()) = β (σ a) p () :=
  congrArg (fun s : P.Sections => s p ()) (h.sections a)

lemma LiesOver.over {E : T.pt → Type*} {e : Sheets E} (h : φ.LiesOver σ α β)
    (k : e.Hom (f.pullSheets d)) (a : A) :
    φ.over k (R.toOver d (α a)) = P.toOver e (β (σ a)) := by ext; exact h.stalk _ _

end Map
end RingSh

namespace ModSh

/-- The underlying sheaf of abelian groups. -/
@[implicit_reducible] def ab (M : ModSh R) : AbSh S := M.toAbSh

section
variable (M : ModSh R) (α : A →+* R.Sections)

/-- Let scalars act on the abelian sheaf. -/
@[implicit_reducible] def scalar : M.ab.Scalar A where
  inst p := Module.compHom (M p) ((R.evalSections p).comp α)
  map a _ _ := M.good_smul ((α a).isGlobal _)

end

section
variable {M M' : ModSh R} {N : ModSh P} {f : Geom T S}
variable {φ : RingSh.Map f R P}

def Hom.ab (u : M.Hom M') : M.ab.Hom M'.ab := u.toAbSh

lemma Hom.linear_ab (u : M.Hom M') (α : A →+* R.Sections) :
    letI := M.scalar α
    letI := M'.scalar α
    u.ab.Linear A :=
  fun p a x => map_smul (u p) (α a p ()) (show M p from x)

def Map.ab (u : Map φ M N) : (f.pullAb M.ab).Hom N.ab where
  app p := (u p).toAddMonoidHom
  map := u.good

lemma Map.semilinear_ab (u : Map φ M N) {σ : A →+* B}
    {α : A →+* R.Sections} {β : B →+* P.Sections} (h : φ.LiesOver σ α β) :
    letI := M.scalar α
    letI := N.scalar β
    u.ab.Semilinear σ := by
  intro p a x
  change u p (α a (f p) () • (show M _ from x)) = β (σ a) p () • u p x
  rw [LinearMap.map_smulₛₗ, h.stalk]

end
end ModSh

/-! ### Module structure on a given abelian sheaf -/

namespace AbSh

def actScalar {K : Type*} [Ring K] {F : AbSh S} (a : F.Scalar K)
    (p : S.pt) (r : K) (x : F.stalk p) : F.stalk p :=
  letI := a; r • x

/-- Extensionality for scalar structures. -/
lemma scalar_ext {K : Type*} [Ring K] {F : AbSh S} {a b : F.Scalar K}
    (h : ∀ p (r : K) (x : F.stalk p),
      actScalar a p r x = actScalar b p r x) :
    a = b := by
  obtain @⟨i, _⟩ := a
  obtain @⟨j, _⟩ := b
  obtain rfl : i = j := funext fun p => Module.ext (funext fun r => funext (h p r))
  rfl

/-- A module structure on an abelian sheaf.

An action induces scalar multiplication on the corresponding sheaf of modules.
-/
structure Action (F : AbSh S) (R : RingSh S) where
  [inst (p : S.pt) : Module (R p) (F.stalk p)]
  map : R.sheets.Map₂ F.sheets F.sheets (fun _ => (· • ·))

namespace Action

variable {F : AbSh S} {G : AbSh T}
variable (a : F.Action R) (b : G.Action P)

@[implicit_reducible] def modSh : ModSh R where
  stalk p := F.stalk p
  instModule := a.inst
  sheets := F.sheets
  good_zero := F.sheets.good_zero _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := fun h k => a.map h k

def smul (p : S.pt) (r : R p) (x : F.stalk p) : F.stalk p :=
  r • (show a.modSh p from x)

@[implicit_reducible] def scalar (α : A →+* R.Sections) : F.Scalar A :=
  a.modSh.scalar α

/-- Restriction of the ring sheaf action along `α` gives the specified `A`-action on each stalk. -/
def InducesScalar [F.Scalar A] (α : A →+* R.Sections) : Prop :=
  ∀ p (r : A) (x : F.stalk p), r • x = a.smul p (α r p ()) x

lemma InducesScalar.eq {a : F.Action R} [k : F.Scalar A] {α : A →+* R.Sections}
    (h : a.InducesScalar α) : k = a.scalar α :=
  scalar_ext h

section

variable {f : Geom T S}

/-- Action-preserving map. -/
def IsMap (φ : RingSh.Map f R P) (u : (f.pullAb F).Hom G) : Prop :=
  ∀ p r x, u.app p (a.smul (f p) r x) = b.smul p (φ p r) (u.app p x)

/-- Pullback of modules, by the base change criterion on stalks. -/
def IsPull (φ : RingSh.Map f R P) (u : (f.pullAb F).Hom G) : Prop :=
  ∀ p, IsBC (φ p) (show a.modSh (f p) → b.modSh p from u.app p)

variable {a b} {φ : RingSh.Map f R P} {u : (f.pullAb F).Hom G}

lemma IsPull.isMap (h : a.IsPull b φ u) : a.IsMap b φ u :=
  fun p => (h p).map_smul

def IsMap.map (h : a.IsMap b φ u) : ModSh.Map φ a.modSh b.modSh where
  stalk p := { u.app p with map_smul' := h p }
  good := u.map

lemma IsPull.map_isBC (h : a.IsPull b φ u) (p : T.pt) :
    IsBC (φ p) (h.isMap.map p) := h p

lemma IsMap.semilinear [F.Scalar A] [G.Scalar B] {σ : A →+* B}
    {α : A →+* R.Sections} {β : B →+* P.Sections}
    (h : a.IsMap b φ u) (hφ : φ.LiesOver σ α β)
    (ha : a.InducesScalar α) (hb : b.InducesScalar β) :
    u.Semilinear σ := by
  rw [ha.eq, hb.eq]
  exact h.map.semilinear_ab hφ

end

end Action
end AbSh

namespace CxSh

variable {C : CxSh S} {D : CxSh T} {f : Geom T S}

/-- `Hom.term` over fixed base. -/
def Hom.termMap (u : (f.pullCx C).Hom D) (i : ℤ) :
    (f.pullAb (C.term i)).Hom (D.term i) :=
  u.term i

lemma Hom.semilinear_iff_termMap [C.Scalar A] [D.Scalar B]
    (u : (f.pullCx C).Hom D) (σ : A →+* B) :
    u.Semilinear σ ↔ ∀ i, (u.termMap i).Semilinear σ :=
  ⟨fun h i p => h p i, fun h p i => h i p⟩

end CxSh

end AbcDConjecture.Transcendence

/-! ### Scalars on schemes -/

open _root_.AlgebraicGeometry AbcDConjecture AbcDConjecture.Transcendence CategoryTheory

namespace AbcDConjecture.AlgebraicGeometry.Scheme.Hom

variable {X Y : _root_.AlgebraicGeometry.Scheme.{0}}
variable {A B : Type} [CommRing A] [CommRing B]

/-- Action on a stalk. -/
def spStalk (f : X ⟶ Sp A) (x : X) : A →+* X.presheaf.stalk x :=
  (Pi.evalRingHom (fun y : X ↦ ↥(X.presheaf.stalk y)) x).comp f.spCoord

lemma spStalk_apply (f : X ⟶ Sp A) (x : X) (a : A) :
    f.spStalk x a = f.spCoord a x := rfl

/-- Action through global sections. -/
def spSections (f : X ⟶ Sp A) : A →+* X.𝒪.Sections :=
  RingSh.intoSections f.spStalk (fun a => Sheets.global_of_regAt
    (fun x => (f.regAt_spCoord a x).to𝒪))

/-- Action through sections on an open. -/
def spSec (f : X ⟶ Sp A) (U : X.Opens) : A →+* X.𝒪.Sec U :=
  (X.𝒪.toSec U).comp f.spSections

lemma spSec_apply (f : X ⟶ Sp A) (U : X.Opens) (a : A) (x : X)
    (u : (TopSite X).ptOver U x) : f.spSec U a x u = f.spStalk x a := rfl

lemma comp_spStalk (h : Y ⟶ X) (f : X ⟶ Sp A) (y : Y) (a : A) :
    (h ≫ f).spStalk y a = h.map𝒪 y (f.spStalk (h y) a) :=
  congrFun (h.comp_spCoord f a) y

lemma spStalk_comp_map (f : X ⟶ Sp B) (σ : A →+* B) (x : X) (a : A) :
    (f ≫ Sp.map σ).spStalk x a = f.spStalk x (σ a) :=
  congrFun (f.spCoord_comp_map σ a) x

lemma comp_spSections (h : Y ⟶ X) (f : X ⟶ Sp A) :
    (h ≫ f).spSections = h.map𝒪.sections.comp f.spSections := by
  ext; exact h.comp_spStalk f _ _

lemma spSections_comp_map (f : X ⟶ Sp B) (σ : A →+* B) :
    (f ≫ Sp.map σ).spSections = f.spSections.comp σ := by
  ext; exact f.spStalk_comp_map σ _ _

lemma liesOver_spSections {f : X ⟶ Sp A} {g : Y ⟶ Sp B} {h : Y ⟶ X} {σ : A →+* B}
    (e : h ≫ f = g ≫ Sp.map σ) :
    h.map𝒪.LiesOver σ f.spSections g.spSections := by
  unfold RingSh.Map.LiesOver
  rw [← comp_spSections, e, spSections_comp_map]

lemma spSec_eq (f : X ⟶ Sp A) (U : X.Opens) (a : A) :
    f.spSec U a = X.secEquiv U (f.appLE ⊤ U le_top (Sp.global a)) := by
  ext x hx
  rw [spSec_apply, spStalk_apply, spCoord_def, rawMap_apply, Sp.raw_eq_germ, secEquiv_apply]
  calc
    _ = X.presheaf.germ (f ⁻¹ᵁ ⊤) x trivial (f.app ⊤ (Sp.global a)) :=
      f.germ_stalkMap_apply ⊤ x trivial (Sp.global a)
    _ = _ := (X.presheaf.germ_res_apply
      (homOfLE (show U ≤ f ⁻¹ᵁ ⊤ from le_top)) x hx.down (f.app ⊤ (Sp.global a))).symm

end AbcDConjecture.AlgebraicGeometry.Scheme.Hom
