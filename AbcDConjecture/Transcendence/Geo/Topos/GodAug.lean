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
public import AbcDConjecture.Transcendence.Geo.Cx.QisoLE
public import AbcDConjecture.Transcendence.Geo.Cx.Semi
public import AbcDConjecture.Transcendence.Geo.Cx.Tower
public import AbcDConjecture.Transcendence.Geo.Topos.CxSh
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.ExactTool
public import AbcDConjecture.Transcendence.Geo.Topos.Godement
public import AbcDConjecture.Transcendence.Geo.Topos.Semi
public import AbcDConjecture.Transcendence.Geo.Topos.Step
public import AbcDConjecture.Transcendence.Geo.Topos.Tower
public import Mathlib.Algebra.Group.Hom.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.GodData
public import AbcDConjecture.Transcendence.Geo.Topos.GodExact
import AbcDConjecture.Transcendence.Geo.Topos.Fiber

/-!
# Godement augmentation

* The augmentation is a quasi - isomorphism for bounded below complexes.
* On any domain, in the lowest degree it gives isomorphism
  from sections cohomology to hypercohomology (and injective in next degree).
* Also: tower stalk comparison whenever finite diagonal.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

open CategoryTheory

variable {S : Site}

namespace CxSh

namespace Tower

open Cx.Tower (vdeg)
open scoped Cx.Tower

variable {X : ℕ → CxSh S} (T : Tower X)

lemma proj_injective_local (p : S.pt) (i : ℤ)
    (h : Site.OftenChart p fun U =>
      ∃ N : ℕ, ∀ n ≥ N, ∀ q, S.ptOver U q → Subsingleton (((X n).stalk q).E (vdeg i n))) :
    Function.Injective ((T.proj p).f i) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨U, x, s, rfl, N, hN⟩ := (T.tot.chartGerm p i).surj_often h a
  let z := fun q (y : S.ptOver U q) => (T.tot.chartEval y).f i s
  have hz : (T.tot.sheets i).Good z := (T.tot.map_sectionEval s).good
  let P := fun n q y => (T.component i n).app q (z q y) = 0
  have hh (n : Fin N) : Site.Near x (P n) := by
    refine ((X n).sheets _).local_eq ((T.component i n).map hz) (Sheets.good_zero _ U) x ?_
    change Cx.Tower.eval n.val ((T.proj p).f i ((T.tot.chartEval x).f i s)) = 0
    rw [ha, map_zero]
  obtain ⟨V, y, j, w, d⟩ := Site.Near.all hh
  change z p x = 0
  rw [← w]
  refine T.good_ext_proj (hz.res j) (Sheets.good_zero _ V)
    (fun q v => ?_) p y
  rw [Pi.zero_apply, Pi.zero_apply, map_zero]
  refine Cx.Tower.tot_ext fun n => ?_
  rw [map_zero]
  rcases lt_or_ge n N with e|e
  · exact d q v ⟨n, e⟩
  · exact (hN n e q (S.map j q v)).elim ..

lemma lift_finite (p : S.pt) (i : ℤ) (a : (T.stalk p).tot.E i)
    (N : ℕ) (ha : ∀ n ≥ N, Cx.Tower.eval n a = 0) :
    ∃ b, (T.proj p).f i b = a := by
  choose U x s hs using (fun n : Fin N => (X n).chartEval_surj _ (Cx.Tower.eval n a))
  obtain ⟨V, y, j, w⟩ := S.refine_family x
  have lift (n : ℕ) :
      ∃ t, ((X n).chartEval y).f _ t = Cx.Tower.eval n a := by
    rcases lt_or_ge n N with h|h
    · let k : Fin N := ⟨n, h⟩
      change ∃ t, ((X k).chartEval y).f _ t = Cx.Tower.eval k.val a
      exact ⟨((X k).chartRes (j k)).f _ (s k), by rw [chartEval_res, w, hs]⟩
    · exact ⟨0, by rw [map_zero, ha n h]⟩
  choose t ht using lift
  exact ⟨(T.germ y).f i ((T.sec _).pack t), Cx.Tower.tot_ext ht⟩

lemma proj_bijective_local (p : S.pt) (i : ℤ)
    (h : Site.OftenChart p fun U =>
      ∃ N : ℕ, ∀ n ≥ N, ∀ q, S.ptOver U q → Subsingleton (((X n).stalk q).E (vdeg i n))) :
    Function.Bijective ((T.proj p).f i) := by
  refine ⟨T.proj_injective_local p i h, fun a => ?_⟩
  obtain ⟨U,⟨x⟩⟩ := S.inhabited p
  obtain ⟨V, y, _, _, N, hN⟩ := h U x
  exact T.lift_finite p i a N (fun n hn => (hN n hn p y).elim ..)

lemma proj_bijective_on (U : Sh S) {b}
    (h : ∀ n q, U q → ((X n).stalk q).IsGE b)
    {p} (x : U p) (i) :
    Function.Bijective ((T.proj p).f i) :=
  T.proj_bijective_local p i <| (U.often_hom x).mono fun _ ⟨k⟩ =>
    ⟨(i - b + 1).toNat, fun n _ q y => h n q (k q y) _ (by vomega)⟩

lemma proj_bijective {b} (h : ∀ n, (X n).IsGE b) (p i) :
    Function.Bijective ((T.proj p).f i) :=
  T.proj_bijective_on (Sh.const S Unit) (fun n q _ => h n q) (p := p) () i

end Tower

variable (A : CxSh S)

/-- Extra codegeneracy on the semicosimplicial stalk complex. -/
def godExtra (p : S.pt) :
    (A.cosimp.stalk p).Extra (A.coact.app p) where
  r := extract A.stalk p
  s n := A.extractNext n p
  retract := extract_coact p
  s_zero n := by
    change (A.extractNext n p).comp ((A.coface 0).app p) = _
    rw [A.coface_zero]
    exact extract_coact (A := A.step n) p
  s_one := A.coact.extract_sky p
  s_succ i := (A.coface i).extract_sky p

lemma qiso_proj_augment (p : S.pt) :
    ((A.godProj p).comp (A.augment.app p)).Qiso := by
  rw [godProj_augment]
  exact (A.godExtra p).qiso_aug _

lemma godProj_bijective (h : A.BoundedBelow) (p i) :
    Function.Bijective ((A.godProj p).f i) := by
  obtain ⟨b, h⟩ := h
  exact A.cosimp.tower.proj_bijective h.step p i

/-- The Godement complex is a resolution (bounded below). -/
lemma augment_qiso (h : A.BoundedBelow) : A.augment.Qiso :=
  fun p => ((A.godProj p).qiso_of_bijective (A.godProj_bijective h p)).cancel_left
    (A.qiso_proj_augment p)

variable {A}

end CxSh

end AbcDConjecture.Transcendence
