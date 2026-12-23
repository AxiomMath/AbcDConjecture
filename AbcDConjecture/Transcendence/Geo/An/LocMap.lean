/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.An.Function
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Immersions on complex points

Preimmersions induce embeddings on absolute and relative complex points and reflect plot
regularity. For open and closed immersions the image is open or closed, respectively.
-/

@[expose] public noncomputable section

namespace AbcDConjecture

open AbcDConjecture _root_.AlgebraicGeometry
open _root_.CategoryTheory Topology Filter AbcDConjecture.Transcendence.Analytic

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y S : Scheme.{0}} {k : Reg}
    {T : Type*} [TopologicalSpace T] [Plots T] {t : T}

local notation "PA" => AbcDConjecture.Transcendence.Analytic.RegAt

variable (f : X ⟶ Y)

theorem range_pt_support [SurjectiveOnStalks f] {K : Type} [Field K] :
    Set.range (f.pt : X.pt K → _) = pt.support ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨z,hz⟩
    let g := y.evalOs' _ hz.symm
    have hk : RingHom.ker ((f.stalkMap z).hom) ≤ RingHom.ker g := by
      intro a ha
      apply RingHom.mem_ker.mpr
      by_contra h
      have hu := (isUnit_map_iff g a).mp (isUnit_iff_ne_zero.mpr h)
      exact (hu.map ((f.stalkMap z).hom)).ne_zero ha
    let h := ((f.stalkMap z).hom).liftOfSurjective (f.stalkMap_surjective z) ⟨g,hk⟩
    have e : h.comp ((f.stalkMap z).hom) = g := RingHom.liftOfSurjective_comp ..
    refine ⟨(X.ptOs z).map h, ?_⟩
    rw [pt.pt_map, pt_ptOs, pt.map_map,e]
    exact y.ptOs_map_evalOs' _ _

theorem isEmbedding_pt [IsPreimmersion f] :
    IsEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨isInducing_iff_nhds.mpr (fun x =>
    le_antisymm (map_le_iff_le_comap.mp f.continuous_pt.continuousAt) ?_), f.pt_injective⟩
  have ht : Tendsto (f.pt ∘ id) (comap f.pt (𝓝 (f.pt x))) (𝓝 (f.pt x)) :=
    map_le_iff_le_comap.mpr le_rfl
  exact tendsto_id'.mp (pt.EvalLimit.of_preimmersion f (u := id)
    (pt.tendsto_iff.mp ht) .rfl).tendsto

theorem isOpenEmbedding_pt [IsOpenImmersion f] :
    IsOpenEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨f.isEmbedding_pt, ?_⟩
  rw [range_pt_support]
  exact f.isOpenEmbedding.isOpen_range.preimage pt.continuous_support

theorem isClosedEmbedding_pt [IsClosedImmersion f] :
    IsClosedEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨f.isEmbedding_pt, ?_⟩
  rw [range_pt_support]
  exact f.isClosedEmbedding.isClosed_range.preimage pt.continuous_support

theorem regAt_pt_comp_iff [IsPreimmersion f] {u : T → X.pt ℂ} :
    PA k (fun z => f.pt (u z)) t ↔ PA k u t :=
  ⟨fun h => (pt.EvalReg.of_preimmersion f (pt.regAt_iff.mp h) .rfl).regAt,
    fun h => (f.regAt_pt _).comp h⟩

variable {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}

def anSupport (π : X ⟶ S) (s : S.pt ℂ) : C(π.An s, X) :=
  ⟨fun x => x.1.support, pt.continuous_support.comp continuous_subtype_val⟩

theorem isEmbedding_an [IsPreimmersion f] (w : f ≫ π' = π) :
    IsEmbedding (f.an (s := s) w) :=
  IsEmbedding.of_comp (f.continuous_an w) continuous_subtype_val
    (f.isEmbedding_pt.comp IsEmbedding.subtypeVal)

theorem regAt_an_comp_iff [IsPreimmersion f] (w : f ≫ π' = π) {u : T → π.An s} :
    PA k (fun z => f.an w (u z)) t ↔ PA k u t := by
  rw [regAt_subtype, regAt_subtype]
  exact f.regAt_pt_comp_iff

theorem range_an_support [SurjectiveOnStalks f] (w : f ≫ π' = π) :
    Set.range (f.an (s := s) w) = (π'.anSupport s) ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · intro hy
    obtain ⟨x,hx⟩ : y.1 ∈ Set.range f.pt := by rw [f.range_pt_support]; exact hy
    exact ⟨⟨x, by rw [← w,pt.pt_comp,hx,y.2]⟩,Subtype.ext hx⟩

theorem isOpenEmbedding_an [IsOpenImmersion f] (w : f ≫ π' = π) :
    IsOpenEmbedding (f.an (s := s) w) :=
  ⟨f.isEmbedding_an w, by
    rw [range_an_support]
    exact f.isOpenEmbedding.isOpen_range.preimage (π'.anSupport s).continuous⟩

end AlgebraicGeometry.Scheme.Hom

end AbcDConjecture
