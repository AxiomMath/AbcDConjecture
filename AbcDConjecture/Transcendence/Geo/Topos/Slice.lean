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
public import AbcDConjecture.Transcendence.Geo.Topos.CxSh
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.Godement
public import AbcDConjecture.Transcendence.Geo.Topos.Rpush
public import AbcDConjecture.Transcendence.Geo.Topos.SiteTower
public import AbcDConjecture.Transcendence.Geo.Topos.Step
public import Mathlib.Algebra.Group.Hom.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.SliceBasic
public import AbcDConjecture.Transcendence.Geo.Topos.GodData
public import AbcDConjecture.Transcendence.Geo.Topos.Pull
public import AbcDConjecture.Transcendence.Geo.Topos.RpushExact

/-!
# Slice invariance

Invariance of discontinuous data for an arrow is enough to get
invariance of cochains for pieces bijective on total points.

Given `Piece.IsSlice`, invariance of stalks implies invariance of
data, ordinary and Godement sections, and resolution. We also get
quasi - isomorphism versions for cochains.
-/

@[expose] public section

open Function

namespace AbcDConjecture.Transcendence.CxSh.Arrow

variable {S : Site} {T : Site}
variable {A : CxSh T} {B : CxSh S}
variable {U : Sh T} {V : Sh S}
variable (u : A.Arrow B) {k : Sh.Piece u.base U V}

lemma bijective_onCochains (hk : Bijective k.total) (i : ℤ)
    (h : ∀ p, V p → Bijective (u.dataMap p i)) :
    Bijective ((u.onCochains k).f i) := by
  rw [← Bijective.of_comp_iff' (B.dataEval_bijective V i)]
  have h' := (Sh.Piece.bijective_act (A := fun p => A.godData i p) hk h).comp
    (A.dataEval_bijective U i)
  refine (congrArg Bijective ?_).mp h'
  exact funext fun s => funext fun _ => funext fun x =>
    (u.dataEval_onCochains k x s).symm

lemma bijective_sky_of_slice (hk : k.IsSlice) (i : ℤ)
    (h : ∀ p, V p → Bijective ((u.app p).f i)) (p) (x : V p) :
    Bijective ((u.sky.app p).f i) :=
  hk.bijective_gOver (A := fun p => (A.stalk p).E i) h p x

lemma bijective_step_of_slice (hk : k.IsSlice) (i : ℤ)
    (h : ∀ p, V p → Bijective ((u.app p).f i)) (n : ℕ) (p) (x : V p) :
    Bijective (((u.step n).app p).f i) := by
  induction n generalizing p with
  | zero => exact u.bijective_sky_of_slice hk i h p x
  | succ n ih => exact (u.step n).bijective_sky_of_slice hk i ih p x

section

variable (hk : k.IsSlice) (h : ∀ p, V p → ∀ i, Bijective ((u.app p).f i))
include hk h

lemma bijective_dataMap (p) (x : V p) (i) : Bijective (u.dataMap p i) :=
  (h p x i).prodMap <| Bijective.piMap <|
    fun n => u.bijective_step_of_slice hk (Cx.Tower.vdeg i (n + 1)) (fun q z => h q z _) n p x

lemma bijective_onCochains_of_slice (i) :
    Bijective ((u.onCochains k).f i) :=
  u.bijective_onCochains hk.bijective i fun p x => u.bijective_dataMap hk h p x i

end

section

variable {u} (hu : u.IsPull) (hk : k.IsSlice)
include hu hk

lemma IsPull.onCochains_of_slice (i) : Bijective ((u.onCochains k).f i) :=
  u.bijective_onCochains_of_slice hk (fun p _ => hu p) i

end

lemma onCochains_factorPull (k : Sh.Piece u.base U V) :
    u.onCochains k =
      (u.hom.onCochains V).comp ((u.base.pullCxArrow A).onCochains k) := by
  rw [← Hom.onCochains_arrow, ← onCochains_comp]
  exact onCochains_congr (ext (Geom.comp_id _).symm fun _ => .refl _) (fun _ _ _ => rfl)

lemma qisoLE_onCochains_of_slice (hk : k.IsSlice) {n : ℤ}
    (h : ∀ p, V p → (u.app p).QisoLE n) : (u.onCochains k).QisoLE n := by
  rw [onCochains_factorPull]
  exact (u.hom.qisoLE_onCochains V h).comp
    ((Cx.Hom.qiso_of_bijective _
      ((u.base.isPull_pullCxArrow A).onCochains_of_slice hk)).qisoLE n)

lemma qiso_onCochains_of_slice (hk : k.IsSlice)
    (h : ∀ p, V p → (u.app p).Qiso) : (u.onCochains k).Qiso :=
  fun i => u.qisoLE_onCochains_of_slice hk (fun p x => (h p x).qisoLE i) i le_rfl

variable {u}

end AbcDConjecture.Transcendence.CxSh.Arrow
