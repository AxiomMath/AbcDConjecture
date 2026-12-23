/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.KrullDimension
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Order.KrullDimension
import Mathlib.Topology.Continuous
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Sober

/-! # Dimension and integrality of the scheme-theoretic image -/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Threshold.BinaryCurve

section Image

variable {X Y : Scheme.{0}} [IsIntegral X] (f : X ⟶ Y) [IsProper f]

omit [IsIntegral X] in
/-- The factor of a proper morphism through its scheme-theoretic image is proper. -/
public theorem image_proper : IsProper f.toImage := by
  have : IsProper (f.toImage ≫ f.imageι) := f.toImage_imageι.symm ▸ inferInstanceAs (IsProper f)
  exact IsProper.of_comp _ f.imageι

/-- The scheme-theoretic image of a proper morphism from an integral scheme is integral. -/
public theorem image_integral : IsIntegral f.image := by
  have := image_proper f
  have hsur : Surjective f.toImage := .of_universallyClosed_of_isDominant _
  have : IrreducibleSpace f.image := hsur.1.irreducibleSpace f.toImage.continuous
  have : IsSchemeTheoreticallyDominant f.toImage := by
    constructor
    let U (i : Y.affineOpens) : f.image.affineOpens := ⟨_, i.2.preimage f.imageι⟩
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top U ?_ fun i => ?_
    · change (⨆ i : Y.affineOpens, (TopologicalSpace.Opens.map f.imageι.base).obj i.1) = _
      refine top_unique fun y _ => ?_
      have hy : f.imageι y ∈ (⨆ i : Y.affineOpens, i.1) := by
        rw [iSup_affineOpens_eq_top]
        trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
    · rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
      exact (RingHom.injective_iff_ker_eq_bot _).mp (f.toImage_app_injective i)
  have : IsReduced f.image := IsSchemeTheoreticallyDominant.isReduced f.toImage
  exact isIntegral_of_irreducibleSpace_of_isReduced _

open TopologicalSpace Topology

/-- A proper image of an integral scheme of dimension at most one has dimension one
if some image point does not specialize to another. -/
public theorem image_dim (hd : topologicalKrullDim X ≤ 1)
    (hne : ∃ x z : X, ¬ f x ⤳ f z) : topologicalKrullDim f.image = 1 := by
  have := image_proper f
  have := image_integral f
  have hsur : Surjective f.toImage := .of_universallyClosed_of_isDominant _
  let g := f.toImage
  let C (x : X) : IrreducibleCloseds X :=
    ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  have lift (S : IrreducibleCloseds f.image) : ∃ y : f.image, IsGenericPoint y (S : Set f.image) :=
    QuasiSober.sober S.isIrreducible S.isClosed
  apply le_antisymm
  · change Order.krullDim (IrreducibleCloseds f.image) ≤ 1
    rw [Order.krullDim_le_one_iff]
    intro S
    by_contra! hbad
    obtain ⟨⟨R, hRS⟩, T, hST⟩ :=
      (show (∃ R, R < S) ∧ ∃ T, S < T from by
        simpa only [isMin_iff_forall_not_lt, isMax_iff_forall_not_lt, not_forall, not_not]
          using hbad)
    obtain ⟨r, hr⟩ := lift R
    obtain ⟨s, hs⟩ := lift S
    obtain ⟨t, ht⟩ := lift T
    obtain ⟨a, ha⟩ := hsur.1 t
    have hts : g a ⤳ s := by
      rw [ha, ht.specializes_iff_mem]
      exact hST.le hs.mem
    obtain ⟨b, hab, hb⟩ := g.isClosedMap.specializingMap hts
    have hsr : g b ⤳ r := by
      rw [hb, hs.specializes_iff_mem]
      exact hRS.le hr.mem
    obtain ⟨c, hbc, hc⟩ := g.isClosedMap.specializingMap hsr
    have hcb : C c < C b := lt_of_le_of_ne (specializes_iff_closure_subset.mp hbc) (by
        intro eq
        have he := congrArg (fun Z : IrreducibleCloseds X => closure (g '' (Z : Set X))) eq
        change closure (g '' closure {c}) = closure (g '' closure {b}) at he
        rw [closure_image_closure g.continuous, closure_image_closure g.continuous,
          Set.image_singleton, Set.image_singleton, hc, hb, hr, hs] at he
        exact hRS.ne (SetLike.coe_injective he))
    have hba : C b < C a := lt_of_le_of_ne (specializes_iff_closure_subset.mp hab) (by
        intro eq
        have he := congrArg (fun Z : IrreducibleCloseds X => closure (g '' (Z : Set X))) eq
        change closure (g '' closure {b}) = closure (g '' closure {a}) at he
        rw [closure_image_closure g.continuous, closure_image_closure g.continuous,
          Set.image_singleton, Set.image_singleton, hb, ha, hs, ht] at he
        exact hST.ne (SetLike.coe_injective he))
    exact ((Order.krullDim_le_one_iff.mp hd (C b)).elim
      (fun hm => hcb.not_ge (hm hcb.le)) (fun hm => hba.not_ge (hm hba.le)))
  · obtain ⟨x, z, hxz⟩ := hne
    let S : IrreducibleCloseds f.image := ⟨closure {g x}, isIrreducible_singleton.closure,
      isClosed_closure⟩
    let T : IrreducibleCloseds f.image := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _,
      isClosed_univ⟩
    apply Order.one_le_krullDim_iff.mpr
    refine ⟨S, T, lt_of_le_of_ne (Set.subset_univ _) ?_⟩
    intro eq
    apply hxz
    have h : g x ⤳ g z := specializes_iff_mem_closure.mpr (by
      change g z ∈ (S : Set f.image)
      rw [eq]
      trivial)
    have hh := h.map f.imageι.continuous
    have hf (y : X) : f.imageι (g y) = f y := by
      change (f.toImage ≫ f.imageι) y = f y
      rw [f.toImage_imageι]
    rwa [hf, hf] at hh

end Image

/-- If a morphism factors through another scheme, the image of its stalk map is contained
in the image of the first factor's stalk map. -/
public theorem stalk_comp_factors {U V W : Scheme.{0}}
    (i : U ⟶ V) (j : V ⟶ W) (g : U ⟶ W) (h : i ≫ j = g) (x : U)
    (z : W.presheaf.stalk (g x)) : g.stalkMap x z ∈ Set.range (i.stalkMap x) := by
  subst g
  exact ⟨j.stalkMap (i x) z, (ConcreteCategory.congr_hom (i.stalkMap_comp j x) z).symm⟩

end AbcDConjecture.Threshold.BinaryCurve
