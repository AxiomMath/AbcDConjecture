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
public import AbcDConjecture.Transcendence.Geo.Topos.CxSh
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.Godement
public import AbcDConjecture.Transcendence.Geo.Cx.Fiber
public import AbcDConjecture.Transcendence.Deep.Lisse.Near

/-!
# Fiber of a map of complexes of sheaves

Uses `Cx.fiber` on stalks, with product sheet structure. Its complex
of sections identifies with the fiber of the map on sections.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.CxSh

variable {S : Site} {A : CxSh S} {B : CxSh S} {A' : CxSh S} {B' : CxSh S}
variable {i : ℤ}

@[implicit_reducible]
def fiber (u : A.Hom B) : CxSh S where
  stalk p := Cx.fiber (u.app p)
  sheets i := (A.sheets i).prod (B.sheets (i-1))
  additive i := inferInstanceAs (((A.sheets i).prod (B.sheets _)).Additive)
  d_map {i j} h _ _ hs := ⟨A.d_map h hs.1,
    (B.map_reindex (show i = j-1 by omega) (u.map i hs.1)).sub
      (B.d_map (by omega) hs.2)⟩

variable {u : A.Hom B} {u' : A'.Hom B'}

namespace fiber

def π (u : A.Hom B) : (fiber u).Hom A where
  app p := Cx.fiber.π (u.app p)
  map _ := Sheets.map_fst _ _

theorem sq_stalk {a : A.Hom A'} {b : B.Hom B'} (h : u'.comp a = b.comp u) (p : S.pt) :
    (u'.app p).comp (a.app p) = (b.app p).comp (u.app p) :=
  congrArg (fun f => f.app p) h

def map (a : A.Hom A') (b : B.Hom B') (h : u'.comp a = b.comp u) :
    (fiber u).Hom (fiber u') where
  app p := Cx.fiber.map _ _ (sq_stalk h p)
  map _ _ _ hs := ⟨a.map _ hs.1, b.map _ hs.2⟩

end fiber

end AbcDConjecture.Transcendence.CxSh
