/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Deep.Lisse.Near
public import AbcDConjecture.Transcendence.Geo.Cx.Basic
public import AbcDConjecture.Transcendence.Geo.TopSite.Basic
public import AbcDConjecture.Transcendence.Geo.TopSite.Reg
public import AbcDConjecture.Transcendence.Geo.Topos.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.CxSh
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.Godement
public import AbcDConjecture.Transcendence.Geo.Topos.Push
public import AbcDConjecture.Transcendence.Geo.Topos.PushCx
public import AbcDConjecture.Transcendence.Geo.Topos.Step
public import Mathlib.Algebra.Group.Hom.Defs
public import AbcDConjecture.Transcendence.Geo.TopSite.Soft
public import AbcDConjecture.Transcendence.Geo.Topos.Fiber

/-!
# Acyclicity of flabby or soft sheaves

If a bounded below complex has flabby terms (or soft terms in the
paracompact Hausdorff case), then global sections has no cohomology
below the lowest stalkwise cohomological degree, and at that degree
one can compute its cohomology as global sections of the cohomology
sheaf. In particular global sections preserves acyclicity. Applying
this to a fiber, global sections preserves quasi - isomorphisms too.

We also check flabbiness of the terms in the Godement resolution.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

open TopSite Set

variable {X : Type} [TopologicalSpace X] {P : Set X → Prop}

namespace CxSh

def Patchable (A : CxSh (TopSite X)) (P : Set X → Prop) : Prop :=
  ∀ i ⦃W⦄, P W → (A.sheets i).Extends W

/-- Each term is flabby. -/
abbrev Flabby (A : CxSh (TopSite X)) : Prop :=
  ∀ i, (A.sheets i).Flabby

/-- Each term is soft. -/
abbrev Soft (A : CxSh (TopSite X)) : Prop :=
  ∀ i, (A.sheets i).Soft

variable {A : CxSh (TopSite X)} {i j : ℤ}

theorem Flabby.soft [ParacompactSpace X] [RegularSpace X] (h : A.Flabby) :
    A.Soft := fun i => (h i).soft

open Sheets Topology

end CxSh

namespace Sheets

variable {A : X → Type*} {B : X → Type*}
  {a : TopSheets A} {b : TopSheets B} {W : Set X}

theorem Extends.prod (ha : a.Extends W) (hb : b.Extends W) :
    (a.prod b).Extends W := by
  intro s hs
  obtain ⟨t, ht, ht'⟩ := ha (((TopSite.subtype W).pull_map (map_fst a b)).global hs)
  obtain ⟨u, hu, hu'⟩ := hb (((TopSite.subtype W).pull_map (map_snd a b)).global hs)
  exact ⟨fun x => (t x, u x), fun V => (ht V).pair (hu V),
    fun x => Prod.ext (ht' x) (hu' x)⟩

end Sheets

namespace CxSh

variable {A : CxSh (TopSite X)} {B : CxSh (TopSite X)}

/-! ### Extension for Godement terms -/

open Function

variable {S : Site} {U : Sh S} {V : Sh S}

theorem res_coind_surj (F : S.pt → Cx) (f : U.Hom V)
    (hf : ∀ p, Injective (f p)) (i) :
    Surjective (((coind F).res f).f i) := by
  intro s
  choose t ht using fun p => (hf p).surjective_comp_right
    (fun x => (extractEval F U p x).f i s)
  obtain ⟨u, hu⟩ := (extractEval_bijective F V i).2 t
  exact ⟨u, extractEval_ext _ fun p x =>
    (congrFun (congrFun hu p) (f p x)).trans (congrFun (ht p) x)⟩

theorem res_step_surj (A : CxSh S) (n) (f : U.Hom V)
    (hf : ∀ p, Injective (f p)) (i) :
    Surjective (((A.step n).res f).f i) := by
  cases n with
  | zero => exact res_coind_surj A.stalk f hf i
  | succ n => exact res_coind_surj (A.step n).stalk f hf i

end CxSh

namespace Sheets

variable {A : X → Type*} {a : TopSheets A}
  [∀ x, Nonempty (A x)]

theorem Flabby.global_hom (h : a.Flabby)
    {B : X → Type*} {b : TopSheets B} (hb : ∀ x, Subsingleton (B x)) (s : b.Hom a) :
    ∃ t, a.Global t ∧ ∀ x v, t x = s x v := by
  have (x : X) : ∃ z, ∀ v, z = s x v := by
    by_cases hx : Nonempty (B x)
    · exact ⟨s x hx.some, fun _ => congrArg _ ((hb x).elim _ _)⟩
    · exact ⟨Classical.ofNonempty, fun v => (hx ⟨v⟩).elim⟩
  choose t ht using this
  have he : a.RegOn {x | Nonempty (B x)} t := by
    rintro x ⟨v⟩
    obtain ⟨U, hx, u, hu, -⟩ := b.exists_good v
    exact ⟨U, hx.down, (s.map hu).congr fun y _ => (ht y _).symm⟩
  obtain ⟨g, hg, hg'⟩ := h.extend_regOn he
  exact ⟨g, hg, fun x v => (hg' x ⟨v⟩).trans (ht x v)⟩

theorem flabby_of_chart
    (h : ∀ (U : (TopSite X).Obj) (s : ((TopSite X).chart U).Hom a),
      ∃ t, a.Global t ∧ ∀ x v, t x = s x v) :
    a.Flabby := by
  refine flabby_of_regOn fun W ho s hs => ?_
  let U : (TopSite X).Obj := ⟨W, ho⟩
  obtain ⟨t, ht, he⟩ := h U ⟨_, (RegOn.good (U := U) hs).map⟩
  exact ⟨t, ht, fun x hx => he x ⟨hx⟩⟩

theorem Flabby.push {Y : Type} [TopologicalSpace Y]
    (h : a.Flabby) (f : Geom (TopSite X) (TopSite Y)) :
    (f.pushSheets a).Flabby := by
  obtain ⟨g, hg, -⟩ := (h isOpen_empty).on (on_empty (s := fun _ => Classical.ofNonempty))
  let : ∀ y, Nonempty (f.Push a y) := fun y => ⟨f.pushGlobal hg y ()⟩
  refine flabby_of_chart fun U s => ?_
  obtain ⟨t, ht, he⟩ := h.global_hom (fun _ => inferInstance)
    ((f.counit a).comp (f.pullHom s))
  refine ⟨_, (f.pushGlobal ht).isGlobal, ?_⟩
  let s' : ((TopSite Y).chart U).Hom (f.pushSheets a) :=
    ⟨fun y _ => f.pushGlobal ht y (), fun V _ _ => (f.pushGlobal ht).isGlobal V⟩
  have e : s' = s := f.push_ext fun x v => by
    refine Eq.trans ?_ (he x v)
    dsimp only [s', Geom.pushGlobal]
    rw [Geom.counit_transpose]
  exact fun y v => congrArg (fun s => s.app y v) e

end Sheets

namespace CxSh

open Function Sheets

variable {A : CxSh (TopSite X)}

theorem Flabby.push {Y : Type} [TopologicalSpace Y]
    (h : A.Flabby) (f : Geom (TopSite X) (TopSite Y)) :
    (f.pushCx A).Flabby :=
  fun i => (h i).push f

variable {B : CxSh (TopSite X)}

end CxSh

end AbcDConjecture.Transcendence
