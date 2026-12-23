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
public import AbcDConjecture.Transcendence.Geo.ModSh.Map
public import AbcDConjecture.Transcendence.Geo.ModSh.Sections
public import AbcDConjecture.Transcendence.Geo.ModSh.Top
public import AbcDConjecture.Transcendence.Geo.ModSh.TopMap
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Transcendence.Geo.TopSite.Basic
public import AbcDConjecture.Transcendence.Geo.TopSite.Local
public import AbcDConjecture.Transcendence.Geo.TopSite.Reg
public import AbcDConjecture.Transcendence.Geo.Topos.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Sheaves.Stalks

/-!
# The structure sheaf of a scheme as a sheaf on its topological site

`𝒪 X` presents the structure sheaf as a `RingSh` on the site `TopSite X`. Its stalks are the usual
structure sheaf stalks, and its locally regular functions are exactly the raw functions satisfying
`RegAt X`.

A scheme morphism `f` induces the map `Hom.map𝒪 f` on these sheaves. The sectionwise equivalence
`secEquiv X U` is compatible with restriction and pullback.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AbcDConjecture.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry AbcDConjecture.Transcendence

variable (X : _root_.AlgebraicGeometry.Scheme.{0})

/-- The germ data of the structure sheaf, assembled from pointwise regularity of raw functions. -/
def germData : RingSh.GermData (fun x : X ↦ ↥(X.presheaf.stalk x)) where
  RegAt := RegAt X
  congr := RegAt.congr
  eventually := RegAt.eventually
  exists_regAt := exists_regAt X
  local_eq := RegAt.eventuallyEq
  zero := regAt_zero X _
  one := regAt_one X _
  add := RegAt.add
  neg := RegAt.neg
  mul := RegAt.mul

/-- The structure sheaf on the topological site of a scheme. -/
@[implicit_reducible]
def 𝒪 : RingSh (TopSite X) := (germData X).ringSh

/-- A stalk of a sheaf of `𝒪 X`-modules is a module over the corresponding structure sheaf stalk.
-/
instance instModulePresheafStalk (M : ModSh (𝒪 X)) (x : X) :
    Module (X.presheaf.stalk x) (M x) := M.instModule x

/-- The structure sheaf presentation has the same regularity predicate at a point. -/
lemma regAt_𝒪 {x : X} {s : Raw X} : (𝒪 X).RegAt x s ↔ RegAt X x s :=
  (germData X).regAt_ringSh

/-- The structure sheaf presentation has the same regularity predicate on a set. -/
lemma regOn_𝒪 {W : Set X} {s : Raw X} : (𝒪 X).RegOn W s ↔ RegOn X W s :=
  ⟨fun h _ hx ↦ (regAt_𝒪 X).mp (h hx), fun h _ hx ↦ (regAt_𝒪 X).mpr (h _ hx)⟩

variable {X}

/-- Pointwise scheme regularity gives regularity for `𝒪 X`. -/
lemma RegAt.to𝒪 {x : X} {s : Raw X} (h : RegAt X x s) : (𝒪 X).RegAt x s :=
  (regAt_𝒪 X).mpr h

/-- Scheme regularity on a set gives regularity on that set for `𝒪 X`. -/
lemma RegOn.to𝒪 {W : Set X} {s : Raw X} (h : RegOn X W s) : (𝒪 X).RegOn W s :=
  (regOn_𝒪 X).mpr h

/-- Multiplication of a module section by a regular raw function preserves regularity at a point. -/
lemma RegAt.smul {M : ModSh (𝒪 X)} {x : X} {s : Raw X} {t : M.Raw}
    (h : RegAt X x s) (ht : M.RegAt x t) : M.RegAt x (s • t) :=
  h.to𝒪.smul ht

variable {Y Z : _root_.AlgebraicGeometry.Scheme.{0}}

namespace Hom

variable (f : X ⟶ Y)

/-- The map of structure sheaves induced by a scheme morphism on the topological sites. -/
@[implicit_reducible]
def map𝒪 : RingSh.Map (TopSite.map f.base.hom) (𝒪 Y) (𝒪 X) where
  stalk x := (f.stalkMap x).hom
  good := Sheets.map_pull_iff.mpr fun x _ h ↦ (((regAt_𝒪 Y).mp h).map f x).to𝒪

/-- The identity scheme morphism induces the identity map on the structure sheaf. -/
lemma map𝒪_id : map𝒪 (𝟙 X) = RingSh.Map.topId (𝒪 X) :=
  RingSh.Map.ext (funext fun x ↦
    CommRingCat.hom_ext_iff.mp (_root_.AlgebraicGeometry.Scheme.Hom.stalkMap_id X x))

/-- The structure sheaf map of a composite is the composite of the corresponding sheaf maps. -/
lemma map𝒪_comp (g : Y ⟶ Z) : map𝒪 (f ≫ g) = (map𝒪 f).topComp (map𝒪 g) :=
  RingSh.Map.ext (funext fun x ↦ CommRingCat.hom_ext_iff.mp (f.stalkMap_comp g x))

end Hom

variable (X)

/-- A section determines a section of `𝒪 X` by taking its germs. -/
def toSec (U : X.Opens) (s : Γ(X, U)) : (𝒪 X).Sec U :=
  (𝒪 X).sheets.mkSec (fun x hx ↦ X.presheaf.germ U x hx.down s) <|
    (regOn_rawOf X U s).to𝒪.good.congr fun _ hx ↦ rawOf_apply X s hx.down

/-- Evaluation of the germ family at a point recovers the germ there. -/
@[simp] lemma toSec_apply (U : X.Opens) (s : Γ(X, U)) (x : X) (hx) :
    toSec X U s x hx = X.presheaf.germ U x hx.down s := rfl

/-- A regular family of germs determines a section by gluing its local representatives. -/
def fromSec (U : X.Opens) (s : (𝒪 X).Sec U) : Γ(X, U) :=
  ((regOn_𝒪 X).mp s.regOn_extend).sectionOf

/-- The germs of the glued section agree with the original family of germs. -/
@[simp] lemma germ_fromSec (U : X.Opens) (s : (𝒪 X).Sec U) (x : X) (hx : x ∈ U) :
    X.presheaf.germ U x hx (fromSec X U s) = s x ⟨hx⟩ :=
  (((regOn_𝒪 X).mp s.regOn_extend).germ_sectionOf x hx).trans (s.extend_of_mem hx)

/-- The ring equivalence between structure sheaf sections and regular families of germs. -/
def secEquiv (U : X.Opens) : Γ(X, U) ≃+* (𝒪 X).Sec U where
  toFun := toSec X U
  invFun := fromSec X U
  left_inv s := TopCat.Presheaf.section_ext X.sheaf U _ s fun x hx ↦ germ_fromSec X U _ x hx
  right_inv s := by ext x hx; exact germ_fromSec X U s x hx.down
  map_add' _ _ := by ext x hx; exact map_add (X.presheaf.germ U x hx.down).hom _ _
  map_mul' _ _ := by ext x hx; exact map_mul (X.presheaf.germ U x hx.down).hom _ _

/-- The section ring equivalence is given pointwise by germs. -/
@[simp] lemma secEquiv_apply {U : X.Opens} (s : Γ(X, U)) (x : X) (hx) :
    secEquiv X U s x hx = X.presheaf.germ U x hx.down s := rfl

/-- Taking the germ of the inverse image under `secEquiv` recovers the value of the section. -/
@[simp] lemma germ_secEquiv_symm {U : X.Opens} (s : (𝒪 X).Sec U) (x : X) (hx : x ∈ U) :
    X.presheaf.germ U x hx ((secEquiv X U).symm s) = s x ⟨hx⟩ :=
  germ_fromSec X U s x hx

/-- Extending the section produced by `secEquiv` by zero gives the associated raw function. -/
@[simp] lemma secEquiv_extend {U : X.Opens} (s : Γ(X, U)) :
    (secEquiv X U s).extend = rawOf X U s := rfl

/-- The section ring equivalence commutes with restriction to a smaller open. -/
lemma secEquiv_res {U V : X.Opens} (i : V ⟶ U) (s : Γ(X, U)) :
    secEquiv X V (X.presheaf.map i.op s) = (secEquiv X U s).res i := by
  ext x hx
  exact X.presheaf.germ_res_apply i x hx.down s

variable {X}

/-- The section ring equivalence commutes with pullback along a scheme morphism. -/
lemma Hom.secEquiv_app (f : X ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) :
    secEquiv X (f ⁻¹ᵁ U) (f.app U s) = (map𝒪 f).app U (secEquiv Y U s) := by
  ext x hx
  exact (f.germ_stalkMap_apply U x hx.down s).symm

end AbcDConjecture.AlgebraicGeometry.Scheme

namespace AbcDConjecture.Transcendence.ModSh.Map

open AbcDConjecture.AlgebraicGeometry.Scheme (𝒪)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (map𝒪 map𝒪_comp map𝒪_id)

variable {X Y Z : _root_.AlgebraicGeometry.Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ Z}
  {M : ModSh (𝒪 X)} {N : ModSh (𝒪 Y)} {P : ModSh (𝒪 Z)}

variable (u : Map (map𝒪 f) N M) (v : Map (map𝒪 g) P N)

/-- Compose two module maps over the composite scheme morphism. -/
def schemeComp : Map (map𝒪 (f ≫ g)) P M where
  stalk x :=
    { toFun := fun s ↦ u x (v (f x) s)
      map_add' := (u.topComp v x).map_add
      map_smul' r s := by
        rw [show map𝒪 (f ≫ g) x r = ((map𝒪 f).topComp (map𝒪 g)) x r from
          congrArg (fun φ : RingSh.Map _ (𝒪 Z) (𝒪 X) ↦ φ x r) (map𝒪_comp f g)]
        exact (u.topComp v x).map_smulₛₗ r s }
  good := (u.topComp v).good

/-- On stalks, composition over scheme morphisms is pointwise composition. -/
@[simp] lemma schemeComp_stalk_apply (x : X) (s : P (g (f x))) :
    u.schemeComp v x s = u x (v (f x) s) := rfl

/-- The map of raw module functions over a composite is the composite of the raw maps. -/
@[simp] lemma schemeComp_rawMap_apply (s : P.Raw) :
    (u.schemeComp v).rawMap s = u.rawMap (v.rawMap s) := rfl

/-- The identity module map over the identity scheme morphism. -/
def schemeId (M : ModSh (𝒪 X)) : Map (map𝒪 (𝟙 X)) M M where
  stalk x :=
    { toFun := fun s ↦ s
      map_add' _ _ := rfl
      map_smul' r s := by
        rw [show map𝒪 (𝟙 X) x r = r from
          congrArg (fun φ : RingSh.Map _ (𝒪 X) (𝒪 X) ↦ φ x r) (map𝒪_id (X := X))]
        rfl }
  good := (topId M).good

/-- The identity module map acts as the identity on each stalk. -/
@[simp] lemma schemeId_stalk_apply (x : X) (s : M x) : schemeId M x s = s := rfl

/-- The identity module map acts as the identity on raw module functions. -/
@[simp] lemma schemeId_rawMap_apply (s : M.Raw) : (schemeId M).rawMap s = s := rfl

end AbcDConjecture.Transcendence.ModSh.Map
