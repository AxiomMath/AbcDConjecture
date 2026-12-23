/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Ultrafield.Basic
public import AbcDConjecture.Transcendence.Geo.Point.Local
public import AbcDConjecture.Transcendence.Geo.Spectral.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Properties

/-!
# Ultraproducts of scheme points

An ultrapoint has support equal to the patch limit, and evaluates regular germs by
ultraproduct. It exists whenever the patch limit exists.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology Filter
open AbcDConjecture.Transcendence
open AbcDConjecture.AlgebraicGeometry.Scheme

namespace AbcDConjecture.Vojta.Geometry

variable {X Y : Scheme.{0}} {ι : Type} (u : Ultrafilter ι) {F : ι → Type} [∀ i, Field (F i)]

/-- A point over the ultraproduct whose support and evaluations are induced by the given points. -/
structure IsUltrapoint (x : ∀ i, pt X (F i)) (a : pt X (Ultrafield u F)) : Prop where
  patch : Spectral.IsLimit (u.map fun i => (x i).support) a.support
  eval {s : Raw X} (hs : RegAt X a.support s) :
    a.eval s = Ultrafield.mk (fun i => (x i).eval s)

namespace IsUltrapoint

variable {u} {x : ∀ i, pt X (F i)} {a b : pt X (Ultrafield u F)}

lemma support (ha : IsUltrapoint u x a) :
    Tendsto (fun i => (x i).support) u (𝓝 a.support) :=
  ha.patch.le_nhds

lemma specializes (ha : IsUltrapoint u x a) {c : X}
    (hc : Tendsto (fun i => (x i).support) u (𝓝 c)) :
    a.support ⤳ c :=
  ha.patch.specializes hc

lemma unique (ha : IsUltrapoint u x a) (hb : IsUltrapoint u x b) :
    a = b := by
  have e := ha.patch.unique hb.patch
  refine a.eq_of_eval_reg b e fun s hs => (ha.eval hs).trans (hb.eval ?_).symm
  rwa [← e]

lemma map (ha : IsUltrapoint u x a) (f : X ⟶ Y) [QuasiCompact f] :
    IsUltrapoint u (fun i => Hom.pt f (x i)) (Hom.pt f a) where
  patch := by
    simpa only [pt.support_pt, Ultrafilter.map_map, Function.comp_def] using
      ha.patch.map f.isSpectralMap
  eval {s} hs := by
    rw [pt.support_pt] at hs
    simpa only [pt.eval_pt] using ha.eval (hs.map f _)

end IsUltrapoint

private lemma isUnit_patch {x : ∀ i, pt X (F i)} {c : X}
    (h : Spectral.IsLimit (u.map fun i => (x i).support) c)
    {s : Raw X} (hs : RegAt X c s) (hne : ∀ᶠ i in u, (x i).eval s ≠ 0) :
    IsUnit (s c) := by
  obtain ⟨V, hc, hr⟩ := hs.exists_regOn
  obtain ⟨U, hU, hc', hUV⟩ := exists_isAffineOpen_mem_and_subset hc
  obtain ⟨t, ht⟩ := (hr.mono (show (U : Set X) ⊆ V from hUV)).exists_section
  have hunit (y : X) (hy : y ∈ U) : y ∈ X.basicOpen t ↔ IsUnit (s y) := by
    rw [← ht y hy]
    exact X.mem_basicOpen t y hy
  apply (hunit c hc').mp
  apply (h (X.basicOpen t).isOpen (hU.basicOpen t).isCompact).mpr
  have ev : ∀ᶠ i in u, (x i).support ∈ U := (h U.isOpen hU.isCompact).mp hc'
  change ∀ᶠ i in u, (x i).support ∈ _
  filter_upwards [hne, ev] with i hi hu
  exact (hunit _ hu).mpr ((isUnit_map_iff (x i).evalOs _).mp (isUnit_iff_ne_zero.mpr hi))

/-- The patch limit gives an ultrapoint by evaluating representatives of stalk elements. -/
lemma exists_ultrapoint_of_patch {x : ∀ i, pt X (F i)} {c : X}
    (hc : Spectral.IsLimit (u.map fun i => (x i).support) c) :
    ∃ a, IsUltrapoint u x a := by
  have ht : Tendsto (fun i => (x i).support) u (𝓝 c) := hc.le_nhds
  let v : Raw X →+* Ultrafield u F := Ultrafield.mk.comp (RingHom.pi fun i => (x i).eval)
  choose r hr e using fun b : X.presheaf.stalk c => exists_regAt X b
  have eq (b) (s) (hs : RegAt X c s) (hsb : s c = b) : v (r b) = v s :=
    Ultrafield.mk_eq_mk.mpr
      ((ht.eventually ((hr b).eventuallyEq hs ((e b).trans hsb.symm))).mono
        fun i hi => (x i).eval_congr hi)
  let f : X.presheaf.stalk c →+* Ultrafield u F :=
    { toFun b := v (r b)
      map_zero' := (eq 0 0 (regAt_zero X _) rfl).trans (map_zero _)
      map_one' := (eq 1 1 (regAt_one X _) rfl).trans (map_one _)
      map_add' b d := (eq _ _ ((hr b).add (hr d)) (by simp [e])).trans (map_add ..)
      map_mul' b d := (eq _ _ ((hr b).mul (hr d)) (by simp [e])).trans (map_mul ..) }
  have : IsLocalHom f := by
    constructor
    intro b hb
    rw [← e b]
    exact isUnit_patch _ hc (hr _) (Ultrafield.mk_ne_zero.mp hb.ne_zero)
  refine ⟨(ptOs X c).map f, ?_, ?_⟩
  · rwa [pt.support_map, pt.support_ptOs]
  · intro s hs
    simp only [pt.support_map, pt.support_ptOs] at hs
    rw [pt.eval_map, pt.eval_ptOs]
    exact eq _ _ hs rfl

/-- An ultrapoint exists on a quasicompact, quasiseparated scheme. -/
lemma exists_ultrapoint [CompactSpace X] [QuasiSeparatedSpace X] (x : ∀ i, pt X (F i)) :
    ∃ a, IsUltrapoint u x a := by
  have : SpectralSpace X := ⟨⟩
  exact exists_ultrapoint_of_patch _ (Spectral.isLimit_lim _)

/-- An ordinary limit on a quasiseparated scheme suffices: use an affine neighborhood. -/
lemma exists_ultrapoint_of_tendsto [QuasiSeparatedSpace X] {x : ∀ i, pt X (F i)}
    {c : X} (hc : Tendsto (fun i => (x i).support) u (𝓝 c)) :
    ∃ a, IsUltrapoint u x a := by
  obtain ⟨U, hU, hcU, _⟩ := exists_isAffineOpen_mem_and_subset (show c ∈ (⊤ : X.Opens) from trivial)
  have : IsAffine U.toScheme := hU
  have : SpectralSpace U.toScheme := ⟨⟩
  let v := u.map fun i => (x i).support
  have hr : Set.range U.ι ∈ v := by
    rw [Scheme.Opens.range_ι]
    exact hc (U.isOpen.mem_nhds hcU)
  let w := v.comap U.ι.isOpenEmbedding.injective hr
  have hm : w.map U.ι = v :=
    Ultrafilter.coe_injective (Filter.map_comap_of_mem hr)
  apply exists_ultrapoint_of_patch _ (c := U.ι (Spectral.lim w))
  change Spectral.IsLimit v _
  rw [← hm]
  exact (Spectral.isLimit_lim w).map U.ι.isSpectralMap

end AbcDConjecture.Vojta.Geometry
