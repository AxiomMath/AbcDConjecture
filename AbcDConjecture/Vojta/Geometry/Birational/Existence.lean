/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Vojta.Geometry.Birational.Morphism
public import AbcDConjecture.Vojta.Geometry.Birational.Resolution
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Restrict
import AbcDConjecture.Transcendence.Deep.PBC.Chow
import AbcDConjecture.Transcendence.Geo.Resolution.Main
import AbcDConjecture.Transcendence.Geo.Resolution.Spec
import AbcDConjecture.Transcendence.Geo.Smooth.Reduced
import AbcDConjecture.Vojta.Geometry.Birational.IsomorphismLocus
import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
import AbcDConjecture.Vojta.Geometry.Scheme.Image
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Data.Set.Image
import Mathlib.Topology.Continuous
import Mathlib.Topology.Irreducible

/-!
# Existence of projective resolutions with boundary

An integral proper scheme over a field of characteristic zero admits a projective birational
model on which the inverse image of a proper closed subset has simple normal crossings. If the
original scheme is projective, the morphism can be chosen to be an isomorphism over the smooth
locus away from the closed subset.
-/

public section

open _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry CategoryTheory
open AbcDConjecture.Transcendence

namespace AbcDConjecture.Vojta.Geometry

variable {X : Scheme.{0}} {k : Type} [Field k]

private lemma integral_of_denseOpen [IsIntegral X] (U : X.Opens) (h : Dense (U : Set X)) :
    IsIntegral (U : Scheme) := by
  have : Nonempty (U : Scheme) := h.nonempty.to_subtype
  exact isIntegral_of_isOpenImmersion U.ι

/-- An integral proper scheme over a field admits an integral projective birational model. -/
lemma chow (π : X ⟶ Sp k) [IsIntegral X] [IsProper π] :
    ∃ (Y : Scheme) (p : Y ⟶ X), IsIntegral Y ∧ IsProjective (p ≫ π) ∧ Birat p := by
  obtain ⟨Y, p, U, j, -, hd, hpb, _, _, -, -, hp⟩ := BoxProjective.chow π
  have := integral_of_denseOpen U hd
  refine ⟨Y, p, isIntegral_of_schemeDominant j, hp.isProjective, _, j, ?_, inferInstance, ?_⟩
  · exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip inferInstance
  · rw [hpb.w, Category.id_comp]
    exact ⟨inferInstance, Opens.isDominant_ι hd⟩

variable [CharZero k]

private lemma modification (π : X ⟶ Sp k) [IsIntegral X] [IsProjective π] (U : X.Opens)
    (hd : Dense (U : Set X)) (hs : Smooth (U.ι ≫ π)) :
    ∃ (Y : Scheme) (p : Y ⟶ X), IsIntegral Y ∧ IsProjective (p ≫ π) ∧ Birat p ∧
      U ≤ isoLocus p ∧ Smooth (p ≫ π) ∧ SNC (p ≫ π) (p ⁻¹' (U : Set X)ᶜ) := by
  have := IsProjective.isQuasiProjective π
  let := Resolution.assemblyStep
  have := integral_of_denseOpen U hd
  obtain ⟨M, p, hp⟩ := Resolution.resolve U.ι π hs
  have : IsDominant M.j := ⟨M.dense⟩
  have := AbcDConjecture.AlgebraicGeometry.Smooth.isReduced M.π
  have := irreducibleSpace_of_isDominant M.j
  refine ⟨M.Y, p, isIntegral_of_irreducibleSpace_of_isReduced _, ?_⟩
  rw [hp.over]
  refine ⟨hp.projective_comp inferInstance, ⟨_, M.j, inferInstance, inferInstance, ?_⟩,
    ?_, inferInstance, _, M.V, M.snc, ?_⟩
  · rw [hp.comm]
    exact ⟨inferInstance, Opens.isDominant_ι hd⟩
  · change (U : Set X) ⊆ isoLocus p
    rw [← U.range_ι]
    exact (isIso_iff_range_subset_isoLocus hp.isPullback).mp inferInstance
  · intro y
    rw [Set.preimage_compl, ← U.range_ι, hp.preimage, Set.mem_compl_iff, M.range]
    simp only [not_forall, not_not]

attribute [local instance] IsProjective.isProper

/-- For projective `X`, the resolution is an isomorphism over the smooth locus off `D`.
The boundary `D` may be empty. -/
theorem exists_resolves_projective (π : X ⟶ Sp k) [IsIntegral X] [IsProjective π]
    {D : Set X} (hD : IsClosed D) (hD' : D ≠ Set.univ) :
    ∃ (Y : Scheme) (f : Y ⟶ X), Resolves π D f ∧
      IsIso (f ∣_ (π.smoothLocus ⊓ ⟨_, hD.isOpen_compl⟩)) := by
  have hs : Smooth (π.smoothLocus.ι ≫ π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,
      ← Scheme.Hom.preimage_smoothLocus_eq π.smoothLocus.ι π]
    exact top_unique fun x _ => x.2
  obtain ⟨Y, p, _, _, hb, hi, _, -⟩ :=
    modification π _ π.dense_smoothLocus_of_perfectField hs
  have := hb.isDominant
  let U : Y.Opens := p ⁻¹ᵁ ⟨Dᶜ, hD.isOpen_compl⟩
  obtain ⟨Z, q, hZ, hq, hb', hi', -, hn⟩ := modification (p ≫ π) U
    (U.isOpen.dense (p.denseRange.exists_mem_open hD.isOpen_compl (Set.nonempty_compl.mpr hD')))
    inferInstance
  refine ⟨Z, q ≫ p, ⟨hZ, (Category.assoc q p π).symm ▸ hq, hb'.comp hb, ?_⟩, ?_⟩
  · rw [Category.assoc]
    rwa [show (U : Set Y) = (p ⁻¹' D)ᶜ from rfl, compl_compl] at hn
  · rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' (isIso_restrict_iff.mpr fun _ hx ↦ hi' hx.2)
      (isIso_restrict_iff.mpr (inf_le_left.trans hi))

/-- An integral proper scheme over a field of characteristic zero admits a projective
resolution with simple normal crossings inverse image of any proper closed boundary,
including the empty boundary. -/
theorem exists_resolves (π : X ⟶ Sp k) [IsIntegral X] [IsProper π]
    {D : Set X} (hD : IsClosed D) (hD' : D ≠ Set.univ) :
    ∃ (Y : Scheme) (f : Y ⟶ X), Resolves π D f := by
  obtain ⟨Y, p, _, _, hb⟩ := chow π
  have := hb.isDominant
  have hd : p ⁻¹' D ≠ Set.univ :=
    Set.nonempty_compl.mp (p.denseRange.exists_mem_open hD.isOpen_compl
      (Set.nonempty_compl.mpr hD'))
  obtain ⟨Z, q, hq, -⟩ :=
    exists_resolves_projective (p ≫ π) (hD.preimage p.continuous) hd
  refine ⟨Z, q ≫ p, hq.integral, (Category.assoc q p π).symm ▸ hq.projective,
    hq.birat.comp hb, ?_⟩
  rw [Category.assoc]
  exact hq.snc

end AbcDConjecture.Vojta.Geometry
