/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.An.Basic
public import AbcDConjecture.Transcendence.Geo.Analytic.Plots

/-!
# Smooth and holomorphic plots on complex points

The absolute topology on complex points has smooth and holomorphic plots, functorial and final for
affine tests `Sp R`. On an affine test the plots are determined by all ring coordinates; each
relative point space inherits the subspace plots.

On singular and nonreduced varieties this captures maps **from** manifolds.
Do not expect functions regular on plots to be the correct structure sheaf.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Filter Topology AbcDConjecture.Transcendence.Analytic

namespace AbcDConjecture.AlgebraicGeometry

variable {X Y S S' : Scheme.{0}} {k : Reg}

namespace Scheme.pt

instance complexPlots : Plots (Scheme.pt X ℂ) where
  PlotAt k _ p t :=
    ∃ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X) (q : _ → Scheme.pt (Sp R) ℂ),
      p =ᶠ[𝓝 t] Scheme.Hom.pt g ∘ q ∧
      RegAt k (fun z => ((q z).toRingHom : R → ℂ)) t
  congr := by
    rintro _ _ _ _ _ ⟨R, i, g, q, h, hq⟩ e
    exact ⟨R, i, g, q, e.symm.trans h, hq⟩
  eventually := by
    rintro _ _ _ _ ⟨R, i, g, q, h, hq⟩
    filter_upwards [eventually_eventually_nhds.mpr h, hq.eventually] with _ e a
    exact ⟨R, i, g, q, e, a⟩
  continuousAt := by
    rintro _ _ _ t ⟨R, i, g, q, h, hq⟩
    have hc : ContinuousAt q t :=
      (Sp.isEmbedding_toRingHom R).continuousAt_iff.mpr hq.continuousAt
    exact ((Scheme.Hom.continuous_pt g).continuousAt.comp hc).congr h.symm
  const := by
    intro _ _ _ c
    refine ⟨ℂ, inferInstance, c.hom, fun _ => ⟨𝟙 _⟩, .of_forall fun _ => ?_, regAt_const⟩
    exact Scheme.pt.ext (Category.id_comp _).symm
  mono := by
    rintro _ _ _ _ _ ⟨R, i, g, q, h, hq⟩ he
    exact ⟨R, i, g, q, h, hq.mono he⟩
  precomp := by
    rintro _ _ _ _ v _ ⟨R, i, g, q, h, hq⟩ hv
    exact ⟨R, i, g, q ∘ v, hv.continuousAt.tendsto.eventually h,
      hq.comp hv.regAt⟩

end Scheme.pt

namespace Scheme.Hom

@[fun_prop]
theorem regAt_pt (f : X ⟶ Y) (x : Scheme.pt X ℂ) : RegAt k (Scheme.Hom.pt f) x := by
  refine Eventually.of_forall fun _ => ⟨(continuous_pt f).continuousAt, ?_⟩
  rintro _ _ _ _ _ _ ⟨R, i, g, q, h, hq⟩
  refine ⟨R, i, g ≫ f, q, ?_, hq⟩
  filter_upwards [h] with z hz
  rw [Function.comp_apply, hz, Function.comp_apply, Function.comp_apply, Scheme.pt.pt_comp]

variable (f : X ⟶ Y) {π : X ⟶ S} {s : Scheme.pt S ℂ}

@[fun_prop]
theorem regAt_anOf {π' : Y ⟶ S'} {s' : Scheme.pt S' ℂ}
    (h : ∀ x : An π s, Scheme.Hom.pt π' (Scheme.Hom.pt f x.1) = s') (x : An π s) :
    RegAt k (anOf f h) x :=
  regAt_subtype.mpr ((regAt_pt f _).comp regAt_subtype_val)

@[fun_prop]
theorem regAt_anSq {π' : Y ⟶ S'} {s' : Scheme.pt S' ℂ}
    (g : S ⟶ S') (w : f ≫ π' = π ≫ g) (hs : Scheme.Hom.pt g s = s') (x : An π s) :
    RegAt k (anSq f g w hs) x := regAt_anOf f _ x

@[fun_prop]
theorem regAt_an {π' : Y ⟶ S} (w : f ≫ π' = π) (x : An π s) :
    RegAt k (an f w) x := regAt_anOf f _ x

end Scheme.Hom

namespace Sp

variable {R : Type} [CommRing R]

theorem regAt_toRingHom_apply (x : Scheme.pt (Sp R) ℂ) (r : R) :
    RegAt k (fun y => y.toRingHom r) x := by
  refine Eventually.of_forall fun _ => ⟨(continuous_toRingHom_apply R r).continuousAt, ?_⟩
  rintro _ _ _ _ _ _ ⟨A, i, g, q, h, hq⟩
  refine (hq.apply (Sp.pre g r)).plotAt.congr ?_
  filter_upwards [h] with z hz
  rw [Function.comp_apply, hz, Function.comp_apply]
  conv_rhs => rw [← Sp.map_pre g, Sp.map_pt, Sp.toRingHom_pt]
  rfl

theorem regAt_toRingHom (x : Scheme.pt (Sp R) ℂ) :
    RegAt k (fun y => (y.toRingHom : R → ℂ)) x :=
  regAt_pi'.mpr (Eventually.of_forall fun _ _ => regAt_toRingHom_apply _ _)

variable {T : Type*} [TopologicalSpace T] [Plots T] {t : T}

theorem regAt_point_iff {x : T → Scheme.pt (Sp R) ℂ} :
    RegAt k x t ↔ RegAt k (fun t => ((x t).toRingHom : R → ℂ)) t := by
  refine ⟨fun hx => (regAt_toRingHom _).comp hx, fun h => ?_⟩
  filter_upwards [h.eventually] with a ha
  refine ⟨(isEmbedding_toRingHom R).continuousAt_iff.mpr ha.continuousAt, ?_⟩
  rintro _ hk _ p _ rfl hp
  exact ⟨R, inferInstance, 𝟙 _, x ∘ p,
    .of_forall fun _ => (Scheme.pt.pt_id _).symm,
    (ha.mono hk).comp hp.regAt⟩

theorem regAt_pt_iff {x : T → R →+* ℂ} :
    RegAt k (fun t => Sp.pt (x t)) t ↔ RegAt k (fun t => (x t : R → ℂ)) t := by
  rw [regAt_point_iff]
  simp only [Sp.toRingHom_pt]

end Sp

end AbcDConjecture.AlgebraicGeometry
