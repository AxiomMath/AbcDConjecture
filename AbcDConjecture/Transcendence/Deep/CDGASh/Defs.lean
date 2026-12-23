/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Deep.CDGA.Basic
public import AbcDConjecture.Transcendence.Deep.Comonad.Finite
public import AbcDConjecture.Transcendence.Geo.ModSh.Map

/-!
# Sheaves of CDGAs

A `CDGASh` consists of a CDGA at each stalk with sheets so that
algebraic operations are sheaf morphisms and degree predicates
define subsheaves (`Sheets.Open`). In particular there is the
degree-zero sheaf of rings, and a sheaf of modules in each degree.

We use maps across sites:

A map `Map f A B` lies over a fixed geometric map `f` in the opposite direction. A `Hom A B` lies
over the identity. An `Arrow A B` specifies both the base map and the map over it. Pre- or
postcomposition with a vertical map leaves the geometric base map unchanged.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Transcendence

universe u v

/-- A sheaf of CDGAs on a pointed site, with homogeneous pieces defined by open predicates. -/
structure CDGASh (S : Site.{u}) where
  stalk : S.pt → CDGA.{v}
  sheets : Sheets (fun p => stalk p)
  additive : sheets.Additive
  hasMul : sheets.HasMul
  open_deg (i : ℤ) : sheets.Open (fun p x => x ∈ (stalk p).deg i)
  map_sign : sheets.Map sheets (fun p => (stalk p).sign)
  map_d : sheets.Map sheets (fun p => (stalk p).d)

namespace CDGASh

variable {S : Site} {T : Site} {U : Site} {V : Site}

attribute [instance] additive hasMul

section

variable (A : CDGASh S)

abbrev Raw := ∀ p, A.stalk p

/-- Sheets in a given degree. -/
@[implicit_reducible]
def pieceSheets (i : ℤ) : Sheets (fun p => (A.stalk p).Piece i) :=
  A.sheets.induceOpen (fun _ => GA.Piece.val) (fun _ => GA.Piece.val_injective)
    ((A.open_deg i).congr (fun _ _ => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by
      rintro ⟨x, rfl⟩; exact x.property⟩))

lemma map_piece_val (i : ℤ) : (A.pieceSheets i).Map A.sheets (fun _ => GA.Piece.val) :=
  fun _ _ h => h

instance pieceSheets_additive (i : ℤ) : (A.pieceSheets i).Additive where
  zero _ := A.sheets.good_zero _
  add _ _ _ h k := (A.map_piece_val i h).add (A.map_piece_val i k)
  neg _ _ h := (A.map_piece_val i h).neg

/-- Sheaf of rings in degree zero. -/
@[implicit_reducible]
def deg0 : RingSh S where
  stalk p := (A.stalk p).deg0
  sheets := A.pieceSheets 0
  good_zero := (A.pieceSheets 0).good_zero _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_one := A.sheets.good_one _
  good_mul h k := (A.map_piece_val _ h).mul (A.map_piece_val _ k)

/-- Total ring as module over degree zero. -/
@[implicit_reducible]
def total : ModSh A.deg0 where
  stalk p := A.stalk p
  instModule p := (inferInstance : Module (A.stalk p).deg0 (A.stalk p))
  sheets := A.sheets
  good_zero := A.sheets.good_zero _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul h k := (A.map_piece_val _ h).mul k

/-- The homogeneous piece as a sheaf of modules over the degree-zero sheaf. -/
@[implicit_reducible]
def piece (i : ℤ) : ModSh A.deg0 where
  stalk p := (A.stalk p).Piece i
  instModule p := (inferInstance : Module (A.stalk p).deg0 ((A.stalk p).Piece i))
  sheets := A.pieceSheets i
  good_zero := (A.pieceSheets i).good_zero _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul h k := (A.map_piece_val _ h).mul (A.map_piece_val _ k)

end

/-! ## Maps and arrows -/

/-- Map across a fixed geometric base. -/
structure Map (f : Geom T S) (A : CDGASh S) (B : CDGASh T) where
  app (p : T.pt) : (A.stalk (f p)).Hom (B.stalk p)
  map : (f.pullSheets A.sheets).Map B.sheets (fun p => (app p).f)

/-- Vertical map. -/
abbrev Hom (A : CDGASh S) (B : CDGASh S) := Map (.id S) A B

/-- An arrow together with its geometric base map. -/
structure Arrow (A : CDGASh S) (B : CDGASh T) where
  base : Geom T S
  toMap : Map base A B

variable {f f' : Geom T S} {g : Geom U T}
variable {A : CDGASh S} {B : CDGASh T} {C : CDGASh U} {D : CDGASh V}
variable {A' : CDGASh S} {B' : CDGASh T}

abbrev Arrow.app (u : A.Arrow B) := u.toMap.app

namespace Map

@[ext]
lemma ext {u v : Map f A B} (h : ∀ p, u.app p = v.app p) : u = v := by
  cases u; cases v; cases funext h; rfl

@[implicit_reducible]
def arrow (u : Map f A B) : A.Arrow B := ⟨_, u⟩

lemma arrow_injective : Function.Injective (arrow : Map f A B → _) := by
  intro u v h; cases h; rfl

@[simp] lemma arrow_inj {u v : Map f A B} : u.arrow = v.arrow ↔ u = v :=
  arrow_injective.eq_iff

def castBase (u : Map f A B) (e : f = f') : Map f' A B := e ▸ u

@[simp] lemma castBase_arrow (u : Map f A B) (e : f = f') :
    (u.castBase e).arrow = u.arrow := by cases e; rfl

def id (A : CDGASh S) : A.Hom A where
  app _ := .id _
  map := by rw [Geom.pull_id]; exact .id _

def comp (v : Map g B C) (u : Map f A B) : Map (f.comp g) A C where
  app p := (v.app p).comp (u.app (g p))
  map := u.map.pull_trans v.map

lemma vertical (u : A.Hom A') : A.sheets.Map A'.sheets (fun p => (u.app p).f) := by
  have h := u.map
  rw [Geom.pull_id] at h
  exact h

/-- Precomposition by a vertical map. -/
def pre (u : Map f A B) (v : A'.Hom A) : Map f A' B where
  app p := (u.app p).comp (v.app (f p))
  map := u.map.comp (f.pull_map v.vertical)

/-- Postcomposition by a vertical map. -/
def post (u : Map f A B) (v : B.Hom B') : Map f A B' where
  app p := (v.app p).comp (u.app p)
  map := v.vertical.comp u.map

/-- Point map with prescribed first point. -/
def app' (u : Map f A B) (p) (q) (e : f p = q) : (A.stalk q).Hom (B.stalk p) :=
  e ▸ u.app p

@[simp] lemma app'_rfl (u : Map f A B) (p) : u.app' p _ rfl = u.app p := rfl

end Map

namespace Arrow

lemma ext {u v : A.Arrow B} (e : u.base = v.base)
    (h : ∀ p, u.app p ≍ v.app p) : u = v := by
  cases u; cases v; cases e
  cases Map.ext (fun p => eq_of_heq (h p))
  rfl

@[implicit_reducible]
def id (A : CDGASh S) : A.Arrow A := (Map.id A).arrow

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C :=
  (v.toMap.comp u.toMap).arrow

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  ext (u.base.comp_id) fun _ => .rfl

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  ext (u.base.id_comp) fun _ => .rfl

end Arrow

namespace Map

@[simp] lemma id_arrow (A : CDGASh S) : (id A).arrow = .id _ := rfl

@[simp] lemma comp_arrow (v : Map g B C) (u : Map f A B) :
    (v.comp u).arrow = v.arrow.comp u.arrow := rfl

@[simp] lemma pre_arrow (u : Map f A B) (v : A'.Hom A) :
    (u.pre v).arrow = u.arrow.comp v.arrow :=
  Arrow.ext f.id_comp.symm fun _ => .rfl

@[simp] lemma post_arrow (u : Map f A B) (v : B.Hom B') :
    (u.post v).arrow = v.arrow.comp u.arrow :=
  Arrow.ext f.comp_id.symm fun _ => .rfl

end Map

namespace Map

variable (u : Map f A B)

def rawMap : A.Raw →+* B.Raw where
  toFun x p := (u.app p).f (x (f p))
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

@[simp] lemma id_rawMap (A : CDGASh S) : (id A).rawMap = .id _ := rfl

@[simp] lemma comp_rawMap_apply (v : Map g B C) (x : A.Raw) :
    (v.comp u).rawMap x = v.rawMap (u.rawMap x) := rfl

@[simp] lemma castBase_rawMap (e : f = f') :
    (u.castBase e).rawMap = u.rawMap := by subst f'; rfl

lemma map_piece (i : ℤ) :
    (f.pullSheets (A.pieceSheets i)).Map (B.pieceSheets i)
      (fun p => (u.app p).component i) :=
  fun _ _ h => u.map (f.pull_map (A.map_piece_val i) h)

@[implicit_reducible]
def deg0 : RingSh.Map f A.deg0 B.deg0 where
  stalk p := (u.app p).f0
  good := u.map_piece 0

@[simp] lemma deg0_rawMap_val (x : A.deg0.Raw) (p) :
    (u.deg0.rawMap x p).val = u.rawMap (fun q => (x q).val) p := rfl

def total : ModSh.Map u.deg0 A.total B.total where
  stalk p := {
    __ := (u.app p).f.toAddMonoidHom
    map_smul' := (u.app p).map_smul
  }
  good := u.map

def piece (i : ℤ) : ModSh.Map u.deg0 (A.piece i) (B.piece i) where
  stalk p := {
    __ := (u.app p).component i
    map_smul' := (u.app p).component_smul i
  }
  good := u.map_piece i

end Map

/-! ## Pullback and constant sheaf -/

/-- The inverse image along a geometric map of sites. -/
@[implicit_reducible]
def pull (A : CDGASh S) (f : Geom T S) : CDGASh T where
  stalk p := A.stalk (f p)
  sheets := f.pullSheets A.sheets
  additive := f.pull_additive A.sheets
  hasMul := f.pull_hasMul A.sheets
  open_deg i := (A.open_deg i).pull f
  map_sign := f.pull_map A.map_sign
  map_d := f.pull_map A.map_d

def Map.fromPull (u : Map f A B) : (A.pull f).Hom B where
  app := u.app
  map := by rw [Geom.pull_id]; exact u.map

end CDGASh

lemma Sheets.const_open_pred (S : Site) {X : Type*} (P : X → Prop) :
    (Sheets.const S X).Open (fun _ => P) :=
  ((Sheets.map_const S (Subtype.val (p := P))).open_range).congr (by simp)

namespace CDGASh

variable {S : Site} {T : Site} {U : Site}

@[implicit_reducible]
def const (S : Site) (A : CDGA) : CDGASh S where
  stalk _ := A
  sheets := .const S A
  additive := Sheets.const_additive S _
  hasMul := {
    one := Sheets.global_const S 1
    mul := Sheets.map₂_const S _
  }
  open_deg _ := Sheets.const_open_pred S _
  map_sign := Sheets.map_const S _
  map_d := Sheets.map_const S _

variable {A : CDGA} {B : CDGA} {C : CDGA}

def constMap (f : Geom T S) (u : A.Hom B) : Map f (const S A) (const T B) where
  app _ := u
  map := by
    unfold const
    dsimp only
    rw [Geom.pull_const]
    exact Sheets.map_const T u.f

@[simp] lemma constMap_id : constMap (.id S) (.id A) = .id _ := rfl

def fromConst {D : CDGASh T} (f : Geom T S)
    (u : ∀ p, A.Hom (D.stalk p))
    (h : ∀ x : A, D.sheets.Global (fun p => (u p).f x)) :
    Map f (const S A) D where
  app := u
  map := by
    change (f.pullSheets (.const S A)).Map _ _
    rw [Geom.pull_const]
    exact Sheets.map_from_const h

end CDGASh

namespace CDGASh

/-! ## Rings in degree zero -/

variable {S : Site} {T : Site} {U : Site}

@[implicit_reducible]
def only (R : RingSh S) : CDGASh S where
  stalk p := .only (R p)
  sheets := R.sheets
  additive := (inferInstance : R.sheets.Additive)
  hasMul := (inferInstance : R.sheets.HasMul)
  open_deg i := by
    change R.sheets.Open _
    by_cases e : i = 0
    · exact (Sheets.open_true R.sheets).congr (fun p x =>
        iff_of_true trivial ((GA.mem_only_deg _ x i).mpr (.inl e)))
    · have h : R.sheets.Map R.sheets (fun _ _ => 0) :=
        fun _ _ _ => R.good_zero
      exact ((Sheets.Map.id _).open_equal h).congr (fun p x =>
        ((GA.mem_only_deg _ x i).trans (or_iff_right e)).symm)
  map_sign := .id R.sheets
  map_d := fun _ _ _ => R.good_zero

variable {A : CDGASh S} {B : CDGASh T} {C : CDGASh U}
variable {R : RingSh S} {R' : RingSh T} {R'' : RingSh U}
variable {f : Geom T S} {g : Geom U T}

def onlyMap (φ : RingSh.Map f R R') : Map f (only R) (only R') where
  app p := CDGA.onlyMap (φ p)
  map := φ.good

@[simp] lemma onlyMap_id : onlyMap (.id R) = .id _ := rfl

/-! ## Constants -/

lemma open_cycles (A : CDGASh S) : A.sheets.Open (fun p x => x ∈ (A.stalk p).cycles) :=
  A.map_d.open_equal (g := fun _ _ => 0) (fun _ _ _ => A.sheets.good_zero _)

lemma open_constants (A : CDGASh S) :
    A.deg0.sheets.Open (fun p x => x ∈ (A.stalk p).constants) :=
  A.open_cycles.preimage (A.map_piece_val 0)

/-- The sheaf of degree-zero elements killed by the differential. -/
@[implicit_reducible]
def constants (A : CDGASh S) : RingSh S where
  stalk p := (A.stalk p).constants
  sheets := A.open_constants.sub
  good_zero := A.deg0.good_zero
  good_one := A.deg0.good_one
  good_add h k := A.deg0.good_add (A.open_constants.map_val h) (A.open_constants.map_val k)
  good_mul h k := A.deg0.good_mul (A.open_constants.map_val h) (A.open_constants.map_val k)
  good_neg h := A.deg0.good_neg (A.open_constants.map_val h)

lemma constants_map (A : CDGASh S) :
    A.constants.sheets.Map A.sheets (fun p (x : (A.stalk p).constants) => x.val.val) :=
  fun _ _ h => h

def Map.constants (u : Map f A B) : RingSh.Map f A.constants B.constants where
  stalk p := (u.app p).constants
  good _ _ h := u.map (f.pull_map A.constants_map h)

@[simp] lemma Map.id_constants :
    (Map.id A).constants = .id _ := rfl

def onlyLift (φ : RingSh.Map f R B.constants) : Map f (only R) B where
  app p := CDGA.onlyLift (φ p)
  map := B.constants_map.comp φ.good

def Map.ofOnly (u : Map f (only R) B) : RingSh.Map f R B.constants where
  stalk p := CDGA.onlyLiftEquiv.symm (u.app p)
  good _ _ h := u.map h

@[simp] lemma ofOnly_onlyLift (φ : RingSh.Map f R B.constants) :
    (onlyLift φ).ofOnly = φ := rfl

@[simp] lemma onlyLift_ofOnly (u : Map f (only R) B) : onlyLift u.ofOnly = u := rfl

end CDGASh

end AbcDConjecture.Transcendence
