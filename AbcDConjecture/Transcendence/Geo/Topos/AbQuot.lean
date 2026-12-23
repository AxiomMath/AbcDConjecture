/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Deep.Comonad.Finite
public import AbcDConjecture.Transcendence.Geo.Topos.AbMaps
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.Geom
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Exact.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.AbArrow
public import AbcDConjecture.Transcendence.Geo.Topos.Quotient

/-!
# Quotients of abelian sheaves

`AbSh.quot`: quotient by an open subgroup in stalks. Special case:
cokernel.

The quotient uses the corresponding quotient of the sheets, with the quotient groups on stalks.
-/

@[expose] public section

namespace AbcDConjecture.Transcendence

variable {S T : Site}

namespace AbSh

variable {A : AbSh S} {B : AbSh S} {C : AbSh S} {D : AbSh S}

section

variable (A) (P : A.Subgroups)
variable (h : A.IsOpenSub P)

include h in
lemma open_mkQ : A.sheets.KernelPairOpen (fun p => QuotientAddGroup.mk' (P p)) := by
  intro _ _ _ hs ht _ x e
  obtain ⟨_, y, i, rfl, hy⟩ := h (hs.sub ht) x (QuotientAddGroup.eq_iff_sub_mem.mp e)
  exact ⟨_, y, i, rfl, fun q z => QuotientAddGroup.eq_iff_sub_mem.mpr (hy q z)⟩

def quotSheets : Sheets (fun p => (A.stalk p) ⧸ (P p)) :=
  A.sheets.quotient _ (open_mkQ A P h) (fun p => QuotientAddGroup.mk'_surjective (P p))

/-- Quotient by an open subgroup family. -/
abbrev quot : AbSh S where
  stalk p := AddCommGrpCat.of ((A.stalk p) ⧸ (P p))
  sheets := A.quotSheets P h
  additive := Sheets.Map.additive_of_surjective (fun p => QuotientAddGroup.mk' (P p))
    (Sheets.map_quotient ..) (fun p => QuotientAddGroup.mk'_surjective (P p))

def mkQ : A.Hom (A.quot P h) :=
  ⟨fun p => QuotientAddGroup.mk' (P p), Sheets.map_quotient ..⟩

lemma mkQ_surjective (p : S.pt) : Function.Surjective ((A.mkQ P h).app p) :=
  QuotientAddGroup.mk'_surjective (P p)

@[simp] lemma mkQ_eq_zero (p : S.pt) (x) :
    (A.mkQ P h).app p x = 0 ↔ x ∈ P p :=
  QuotientAddGroup.eq_zero_iff x

end

section

variable {P : A.Subgroups} {E : AbSh T}

def Hom.liftQ (f : A.Hom B) (h : A.IsOpenSub P)
    (hf : ∀ p, P p ≤ (f.app p).ker) : (A.quot P h).Hom B where
  app p := QuotientAddGroup.lift (P p) (f.app p) (hf p)
  map := (A.mkQ P h).map.of_surjective (A.mkQ_surjective P h) f.map

@[implicit_reducible]
def Arrow.liftQ (f : A.Arrow E) (h : A.IsOpenSub P)
    (hf : ∀ p, P (f.base p) ≤ (f.app p).ker) :
    (A.quot P h).Arrow E where
  base := f.base
  app p := QuotientAddGroup.lift _ _ (hf p)
  map := (f.base.pull_map (A.mkQ P h).map).of_surjective
    (fun p => A.mkQ_surjective _ _ (f.base p)) f.map

def Hom.mapQuot (f : A.Hom B) {Q : B.Subgroups}
    (h : A.IsOpenSub P) (k : B.IsOpenSub Q)
    (hf : ∀ p, ∀ x ∈ P p, f.app p x ∈ Q p) :
    (A.quot P h).Hom (B.quot Q k) :=
  ((B.mkQ Q k).comp f).liftQ h fun p _ hx => (mkQ_eq_zero ..).mpr (hf p _ hx)

@[implicit_reducible]
def Arrow.mapQuot (f : A.Arrow E) {Q : E.Subgroups}
    (h : A.IsOpenSub P) (k : E.IsOpenSub Q)
    (hf : ∀ p, ∀ x ∈ P (f.base p), f.app p x ∈ Q p) :
    (A.quot P h).Arrow (E.quot Q k) :=
  (Arrow.ofHom f.base ((E.mkQ Q k).comp f.hom)).liftQ h
    (fun p _ hx => (mkQ_eq_zero ..).mpr (hf p _ hx))

end

namespace Hom

variable (f : A.Hom B)

abbrev range : AbSh S :=
  B.sub (fun p => (f.app p).range) f.map.open_range

lemma range_open : B.IsOpenSub (fun p => (f.app p).range) :=
  f.map.open_range

def toRange : A.Hom f.range :=
  f.liftSub f.range_open fun _ x => ⟨x, rfl⟩

def rangeι : f.range.Hom B :=
  B.subtype _ f.range_open

@[simp] lemma rangeι_toRange : f.rangeι.comp f.toRange = f := rfl

abbrev cokernel : AbSh S :=
  B.quot (fun p => (f.app p).range) f.map.open_range

def cokernelπ : B.Hom f.cokernel :=
  B.mkQ _ f.map.open_range

lemma cokernelπ_exact (p) : Function.Exact (f.app p) (f.cokernelπ.app p) :=
  fun x => mkQ_eq_zero _ _ _ p x

@[simp] lemma cokernelπ_comp : f.cokernelπ.comp f = 0 := by
  ext p x
  exact (f.cokernelπ_exact p _).mpr ⟨x, rfl⟩

def cokernelDesc (g : B.Hom C) (h : g.comp f = 0) : f.cokernel.Hom C :=
  g.liftQ _ fun p _ ⟨x, e⟩ =>
    (congrArg (g.app p) e.symm).trans (congrArg (fun u => Hom.app u p x) h)

@[simp] lemma cokernelDesc_π (g : B.Hom C) (h) : (f.cokernelDesc g h).comp f.cokernelπ = g := rfl

end Hom

end AbSh

end AbcDConjecture.Transcendence
