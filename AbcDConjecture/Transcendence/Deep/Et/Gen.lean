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
public import AbcDConjecture.Transcendence.Geo.TopSite.Basic
import AbcDConjecture.Transcendence.Geo.Topos.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import Mathlib.Topology.Inseparable

/-!
# Generizations in sites presented by points

A generization maps chart elements over one point to chart elements over another,
naturally in the chart. It induces a map on the stalks of every sheaf. On the
site of opens, these maps come from the specialization relation.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

open CategoryTheory

/-- A natural map of the chart fibers at `x` to the chart fibers at `y`. -/
structure Site.Gen (S : Site) (x y : S.pt) where
  on {U : S.Obj} : S.ptOver U x → S.ptOver U y
  nat {U V : S.Obj} (i : U ⟶ V) (t : S.ptOver U x) :
    on (S.map i x t) = S.map i y (on t)

namespace Site.Gen

variable {S : Site} {x y : S.pt} {U V : S.Obj} {A B C : S.pt → Type*}
  {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable (g : S.Gen x y)

private lemma preserve {s : S.Fam A U} {r : S.Fam A V} (hs : a.Good s) (hr : a.Good r)
    (t : S.ptOver U x) (u : S.ptOver V x) (h : s x t = r x u) :
    s y (g.on t) = r y (g.on u) := by
  obtain ⟨W, v, i, j, rfl, rfl⟩ := S.refine_pair t u
  obtain ⟨D, d, k, rfl, e⟩ := a.local_eq (a.res i hs) (a.res j hr) v h
  rw [g.nat, g.nat k, g.nat j, g.nat k]
  exact e y _

lemma act_exists (a : Sheets A) :
    ∃ f : A x → A y, ∀ (U : S.Obj) (s : S.Fam A U), a.Good s → ∀ t, f (s x t) = s y (g.on t) := by
  choose V u r hr e using fun v : A x => a.exists_good v
  exact ⟨fun v => r v y (g.on (u v)), fun _ _ hs _ => g.preserve (hr _) hs _ _ (e _)⟩

/-- The action on the stalks of a sheaf, characterized by `act_good`. -/
def act (a : Sheets A) : A x → A y := (g.act_exists a).choose

/-- Generization of a germ of a section is the germ of the same section at the new point. -/
lemma act_good {s : S.Fam A U} (hs : a.Good s) (t : S.ptOver U x) :
    g.act a (s x t) = s y (g.on t) :=
  (g.act_exists a).choose_spec U s hs t

lemma act_global {s : ∀ p, A p} (hs : a.Global s) :
    g.act a (s x) = s y := by
  obtain ⟨U, ⟨t⟩⟩ := S.inhabited x
  exact g.act_good (hs U) t

lemma act_map₂ {f : ∀ p, A p → B p → C p} (hf : a.Map₂ b c f) (u : A x) (v : B x) :
    g.act c (f x u v) = f y (g.act a u) (g.act b v) := by
  obtain ⟨U, t, s, hs, rfl⟩ := a.exists_good u
  obtain ⟨V, t', i, rfl, r, hr, rfl⟩ := b.exists_good_over t v
  rw [g.act_good hs, g.nat, g.act_good hr]
  exact g.act_good (hf (a.res i hs) hr) t'

/-- Generization on the stalks of an additive sheaf. -/
abbrev actAdd [∀ p, AddCommGroup (A p)] (a : Sheets A) [ha : a.Additive] : A x →+ A y where
  toFun := g.act a
  map_zero' := g.act_global ha.zero
  map_add' := g.act_map₂ ha.add

/-- Generization on the stalks of a sheaf of rings. -/
abbrev actRing (K : RingSh S) : K x →+* K y where
  __ := g.actAdd K.sheets
  map_one' := g.act_global (a := K.sheets) (s := 1) (fun _ => K.good_one)
  map_mul' := g.act_map₂ (a := K.sheets) (b := K.sheets) (c := K.sheets)
    (f := fun _ => (· * ·)) (fun _ _ _ => K.good_mul)

/-- Generization on the stalks of a module sheaf is semilinear. -/
abbrev actMod {K : RingSh S} (M : ModSh K) : M x →ₛₗ[g.actRing K] M y where
  __ := g.actAdd M.sheets
  map_smul' := g.act_map₂ (a := K.sheets) (b := M.sheets) (c := M.sheets)
    (f := fun _ => (· • ·)) (fun _ _ _ => M.good_smul)

variable {X : Type} [TopologicalSpace X] {p q : X}

/-- A generization in the site of opens yields specialization in the opposite direction. -/
lemma specializes (g : (TopSite X).Gen p q) : q ⤳ p :=
  specializes_iff_forall_open.mpr fun U h hx => (g.on (U := ⟨U, h⟩) ⟨hx⟩).down

/-- A specialization induces a generization of chart fibers in the opposite direction. -/
def ofSpecializes (h : q ⤳ p) : (TopSite X).Gen p q where
  on {U} t := ⟨h.mem_open U.isOpen t.down⟩
  nat _ _ := rfl

end Site.Gen
end AbcDConjecture.Transcendence
