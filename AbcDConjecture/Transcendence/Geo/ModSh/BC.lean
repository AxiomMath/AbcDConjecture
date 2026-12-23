/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.ModSh.Map
public import AbcDConjecture.Transcendence.Geo.ModSh.Restrict
public import AbcDConjecture.Transcendence.Geo.QC.BaseChange
import AbcDConjecture.Transcendence.Geo.ModSh.Coact

/-!
# The base-change predicate for ringed site modules

A semilinear map exhibits pullback iff it does so on each point.
Here we use this pointwise condition to define `ModSh.Map.IsBC` and
deduce the universal property (`lift`, `liftMap`).

A map exhibiting base change remains so under further base change. Two models of the same base
change are canonically equivalent.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Transcendence.ModSh.Map

open Function

variable {X : Site} {Y : Site} {Z : Site}
  {R : RingSh X} {S : RingSh Y} {T : RingSh Z}
  {M : ModSh R} {M' : ModSh R}
  {N : ModSh S} {N' : ModSh S}
  {P : ModSh T}
  {f : Geom X Y} {g : Geom Y Z}
  {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {u : Map φ N M} {v : Map ψ P N}

def IsBC (u : Map φ N M) : Prop :=
  ∀ p, AbcDConjecture.Transcendence.IsBC (φ p) (u p)

lemma _root_.AbcDConjecture.Transcendence.RingSh.Map.isBC_toMod (φ : RingSh.Map f S R) :
    φ.toMod.IsBC :=
  fun p ↦ AbcDConjecture.Transcendence.IsBC.ringHom (φ p)

lemma IsBC.comp_iff (hv : v.IsBC) (u : Map φ N M) :
    (u.comp v).IsBC ↔ u.IsBC :=
  forall_congr' fun p ↦ (hv (f p)).comp_iff (u p)

lemma IsBC.comp (hu : u.IsBC) (hv : v.IsBC) :
    (u.comp v).IsBC := (hv.comp_iff u).mpr hu

lemma IsBC.congr (hu : u.IsBC) {f' : Geom X Y} {φ' : RingSh.Map f' S R} {u' : Map φ' N M}
    (e : f = f') (eφ : ∀ s, φ.rawMap s = φ'.rawMap s) (eu : ∀ s, u.rawMap s = u'.rawMap s) :
    u'.IsBC := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw eφ
  obtain rfl := ext_raw eu
  exact hu

namespace IsBC

lemma ext_hom (hu : u.IsBC) {w w' : M.Hom M'}
    (h : ∀ p x, w p (u p x) = w' p (u p x)) : w = w' :=
  Hom.ext (funext fun p ↦ (hu p).ext (h p))

/-- Universal property on the same site. -/
def lift (hu : u.IsBC) (w : Map φ N M') : M.Hom M' where
  stalk p := (hu p).lift (w p)
  good := by
    apply M.map_of_span M' (RingSh.Hom.id R) (fun p ↦ (hu p).lift (w p)) u.good
      (fun p ↦ (hu p).span_range)
    exact fun _ _ hs ↦ (w.good hs).congr (fun p _ ↦ ((hu p).lift_apply _ _).symm)

lemma lift_apply (hu : u.IsBC) (w : Map φ N M') (p : X.pt) (x : N (f p)) :
    hu.lift w p (u p x) = w p x :=
  (hu p).lift_apply _ _

lemma lift_rawMap (hu : u.IsBC) (w : Map φ N M') (s : N.Raw) :
    (hu.lift w).rawMap (u.rawMap s) = w.rawMap s :=
  funext fun p ↦ hu.lift_apply w p _

lemma postcomp_lift (hu : u.IsBC) (w : Map φ N M') :
    u.postcomp (hu.lift w) = w :=
  Map.ext_raw (hu.lift_rawMap w)

lemma iff_lift_bijective (hu : u.IsBC) (w : Map φ N M') :
    w.IsBC ↔ ∀ p, Bijective (hu.lift w p) :=
  forall_congr' fun p ↦ (hu p).iff_lift_bijective _

def homEquiv (hu : u.IsBC) (M' : ModSh R) : M.Hom M' ≃ Map φ N M' where
  toFun := u.postcomp
  invFun := hu.lift
  left_inv w := hu.ext_hom (hu.lift_apply (u.postcomp w))
  right_inv := hu.postcomp_lift

/-- Cartesian universal property: lift over an arbitrary ringed site
map. For a composite only propositionally equal, use `castBase` first. -/
def liftMap (hv : v.IsBC) (φ : RingSh.Map f S R)
    (w : Map (φ.comp ψ) P M) : Map φ N M where
  stalk p := (hv (f p)).liftₛₗ (φ p) (w p)
  good := by
    let t p := (hv (f p)).liftₛₗ (φ p) (w p)
    refine (f.pullMod N).map_of_span M φ.toHom t (f.pull_map v.good)
      (fun p ↦ (hv (f p)).span_range) ?_
    rw [← Geom.pull_comp]
    exact fun _ _ hs ↦ (w.good hs).congr
      (fun p _ ↦ ((hv (f p)).liftₛₗ_apply (φ p) (w p) _).symm)

/-- Base change a map `a` along `φ`.

Here `u` exhibits `M` as the pullback of `N`. In the most common use
`u'` will also exhibit `M'` as the pullback of `N'`, but this isn't
required to construct the induced hom. -/
def baseChange (hu : u.IsBC) (u' : Map φ N' M') (a : N.Hom N') :
    M.Hom M' :=
  hu.lift (u'.precomp a)

lemma baseChange_apply (hu : u.IsBC) (u' : Map φ N' M') (a : N.Hom N')
    (p : X.pt) (x : N (f p)) :
    hu.baseChange u' a p (u p x) = u' p (a (f p) x) :=
  hu.lift_apply _ p x

lemma baseChange_id (hu : u.IsBC) :
    hu.baseChange u (Hom.id N) = Hom.id M :=
  hu.ext_hom (hu.baseChange_apply u (Hom.id N))

lemma baseChange_comp (hu : u.IsBC) {u' : Map φ N' M'} (hu' : u'.IsBC)
    {N'' : ModSh S} {M'' : ModSh R} (u'' : Map φ N'' M'')
    (b : N'.Hom N'') (a : N.Hom N') :
    hu.baseChange u'' (b.comp a) = (hu'.baseChange u'' b).comp (hu.baseChange u' a) :=
  hu.ext_hom (by simp [baseChange_apply])

end IsBC

end AbcDConjecture.Transcendence.ModSh.Map
