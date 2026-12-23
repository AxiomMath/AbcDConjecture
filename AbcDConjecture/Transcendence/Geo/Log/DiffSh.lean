/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Log.Diff
public import AbcDConjecture.Transcendence.Geo.Log.PrelogSh
public import AbcDConjecture.Transcendence.Deep.Comonad.Finite

/-!
# Presentations for sheaves of differential forms

`DiffSh P` places a `Diff` (a type of differential forms) at each stalk
with openness of relation predicates. Compatibility of maps (`Allows`)
is checked stalkwise.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

variable {X : Site} {A : RingSh X}

@[ext]
structure DiffSh (P : PrelogSh A) where
  stalk (p : X.pt) : Diff (P.stalk p)
  open_const : A.sheets.Open (fun p => (stalk p).const)
  open_logConst : P.sheets.Open (fun p => (stalk p).logConst)
  chain_repr {p n u x du} : (stalk p).chain n u x du →
    ∃ (U : X.Obj) (y : X.ptOver U p) (s : A.Fam U) (t ds : Fin n → A.Fam U),
      A.Good s ∧ (∀ i, A.Good (t i)) ∧ (∀ i, A.Good (ds i)) ∧
      s p y = u ∧ (∀ i, t i p y = x i) ∧ (∀ i, ds i p y = du i) ∧
      ∀ q z, (stalk q).chain n (s q z) (fun i => t i q z) (fun i => ds i q z)

namespace DiffSh

variable {Y : Site} {Z : Site} {B : RingSh Y} {C : RingSh Z}
variable {P : PrelogSh A} {Q : PrelogSh B} {R : PrelogSh C}
variable {D : DiffSh P} {E : DiffSh Q} {F : DiffSh R}
variable {f : Geom Y X} {g : Geom Z Y} {a : RingSh.Map f A B} {b : RingSh.Map g B C}
variable {φ : P.Map Q a} {ψ : Q.Map R b}

def Allows (D : DiffSh P) (E : DiffSh Q) (φ : P.Map Q a) : Prop :=
  ∀ p, (D.stalk (f p)).Allows (E.stalk p) (φ.stalk p)

lemma Allows.id (D : DiffSh P) : D.Allows D (.id _) := fun _ => Diff.Allows.id _

lemma Allows.comp (k : E.Allows F ψ) (h : D.Allows E φ) : D.Allows F (ψ.comp φ) :=
  fun p => (k p).comp (h (g p))

lemma Allows.congr (h : D.Allows E φ)
    {f' : Geom Y X} {a' : RingSh.Map f' A B} {φ' : P.Map Q a'}
    (e : f = f') (ea : ∀ s, a.rawMap s = a'.rawMap s) (em : ∀ s, φ.rawMap s = φ'.rawMap s) :
    D.Allows E φ' := by
  cases e
  obtain rfl := RingSh.Map.ext_raw ea
  obtain rfl := PrelogSh.Map.ext_raw em
  exact h

/-! ## Basic presentations -/

@[implicit_reducible]
def constants (P : PrelogSh A) (c : ∀ p, A p → Prop) (l : ∀ p, P.M p → Prop)
    (hc : A.sheets.Open c) (hl : P.sheets.Open l) : DiffSh P where
  stalk p := Diff.constants _ (c p) (l p)
  open_const := hc
  open_logConst := hl
  chain_repr h := False.elim h

@[implicit_reducible]
def abs (P : PrelogSh A) : DiffSh P :=
  constants P _ _ (Sheets.open_false _) (Sheets.open_false _)

@[implicit_reducible]
def overRing (Q : PrelogSh B) (a : RingSh.Map f A B) : DiffSh Q :=
  constants Q (fun p => Set.range (a p)) _ a.good.open_range (Sheets.open_false _)

@[implicit_reducible]
def rel (φ : P.Map Q a) : DiffSh Q :=
  constants Q _ _ a.good.open_range φ.good.open_range

lemma rel_stalk (p : Y.pt) : (rel φ).stalk p = Diff.rel (φ.stalk p) := rfl

variable {K : Type*} [CommRing K]

@[implicit_reducible]
def over (P : PrelogSh A) (σ : K →+* A.Sections) : DiffSh P :=
  constants P (fun p => Set.range ((A.eval _ p ()).comp σ)) _
    (Sheets.map_from_const (f := fun p x => σ x p ()) (fun x => (σ x).isGlobal)).open_range
    (Sheets.open_false _)

@[implicit_reducible]
def join (D D' : DiffSh P) : DiffSh P where
  stalk p := (D.stalk p).join (D'.stalk p)
  open_const := D.open_const.or D'.open_const
  open_logConst := D.open_logConst.or D'.open_logConst
  chain_repr := by
    rintro _ _ _ _ _ (h|h)
    · obtain ⟨_,_,_,_,_,a,b,c,d,e,f,g⟩ := D.chain_repr h
      exact ⟨_,_,_,_,_,a,b,c,d,e,f,fun q z => .inl (g q z)⟩
    · obtain ⟨_,_,_,_,_,a,b,c,d,e,f,g⟩ := D'.chain_repr h
      exact ⟨_,_,_,_,_,a,b,c,d,e,f,fun q z => .inr (g q z)⟩

lemma Allows.join {D' : DiffSh P} {E' : DiffSh Q} (h : D.Allows E φ) (h' : D'.Allows E' φ) :
    (D.join D').Allows (E.join E') φ :=
  fun p => (h p).join (h' p)

/-! ## Constants and relative maps -/

def IsConst (D : DiffSh P) (s : A.Raw) : Prop := ∀ p, (D.stalk p).dx (s p) = 0

def IsLogConst (D : DiffSh P) (s : P.Raw) : Prop := ∀ p, (D.stalk p).dlog (s p) = 0

def Over (D : DiffSh P) (σ : K →+* A.Sections) : Prop :=
  ∀ k, D.IsConst (fun p => σ k p ())

lemma Allows.const (h : D.Allows E φ) {s : A.Raw} (hs : D.IsConst s) :
    E.IsConst (a.rawMap s) := fun p => by
  rw [RingSh.Map.rawMap_apply, ← (h p).omegaMap_dx, hs, map_zero]

lemma Allows.over (h : D.Allows E φ) {σ : K →+* A.Sections} (hs : D.Over σ) :
    E.Over (a.sections.comp σ) :=
  fun k => h.const (hs k)

lemma rel_const (φ : P.Map Q a) (s : A.Raw) : (rel φ).IsConst (a.rawMap s) :=
  fun p => Diff.rel_dx (φ.stalk p) (s (f p))

lemma rel_logConst (φ : P.Map Q a) (s : P.Raw) : (rel φ).IsLogConst (φ.rawMap s) :=
  fun p => Diff.rel_dlog (φ.stalk p) (s (f p))

lemma allows_rel (dx : ∀ s, F.IsConst (b.rawMap (a.rawMap s)))
    (dlog : ∀ s, F.IsLogConst (ψ.rawMap (φ.rawMap s))) :
    (rel φ).Allows F ψ := by
  classical
  intro p
  rw [rel_stalk]
  apply Diff.allows_rel
  · intro x
    have t := dx (Function.update 0 (f (g p)) x) p
    rwa [RingSh.Map.rawMap_apply, RingSh.Map.rawMap_apply, Function.update_self] at t
  · intro x
    have t := dlog (Function.update 1 (f (g p)) x) p
    rwa [PrelogSh.Map.rawMap_apply, PrelogSh.Map.rawMap_apply, Function.update_self] at t

end DiffSh

end AbcDConjecture.Transcendence
