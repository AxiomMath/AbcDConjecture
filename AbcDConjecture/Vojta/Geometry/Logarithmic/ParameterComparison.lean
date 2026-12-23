/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Sets.Closeds
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Smooth.DimensionSmooth
import AbcDConjecture.Transcendence.Geo.SmoothCharts
import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
import AbcDConjecture.Vojta.Geometry.Logarithmic.Chart
import AbcDConjecture.Vojta.Geometry.Logarithmic.ParameterCharts
import AbcDConjecture.Vojta.Geometry.Logarithmic.PerfectField
import AbcDConjecture.Vojta.Geometry.Logarithmic.Reduced
import AbcDConjecture.Vojta.Geometry.Logarithmic.RegularParameters
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings

/-!
# Crossing conditions for reduced boundary ideals

On smooth schemes over a perfect field, crossing ideals are the reduced ideals of NC boundaries.
For SNC, the equivalence with global labels also uses quasi-compactness.
-/

@[expose] public section

open AbcDConjecture CategoryTheory _root_.AlgebraicGeometry TopologicalSpace
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData
open _root_.AlgebraicGeometry.Scheme.IdealSheafData
open AbcDConjecture.Transcendence.Geo.SmoothID (localParameters)

namespace AbcDConjecture.Vojta.Geometry

variable {X : Scheme.{0}} {k : Type} [Field k] {π : X ⟶ Spec (.of k)}
  {I : X.IdealSheafData} {D : Set X}

private lemma parameterSNC_iff_local (π : X ⟶ Spec (.of k)) [Smooth π] :
    HasSimpleNormalCrossings I ↔ localParameters I := by
  refine forall_congr' (fun x => ?_)
  have := isRegularLocalRing π x
  exact parameterEquation_iff (I.stalk x)

/-- A labelled SNC boundary has the stalkwise simple crossing property. -/
lemma SNC.parameterSNC (h : SNC π D) :
    HasSimpleNormalCrossings (vanishingIdeal (Closeds.closure D)) := by
  have := h.smooth
  rw [parameterSNC_iff_local π]
  intro x
  obtain ⟨_, hz⟩ := h.exists_logChart x rfl
  exact hz.parameters

/-- The reduced boundary ideal has the étale-local crossing property. -/
lemma NC.parameterNC (h : NC π D) :
    HasNormalCrossings (vanishingIdeal (Closeds.closure D)) := by
  intro x
  obtain ⟨_, p, hp, ⟨y, rfl⟩, hs⟩ := h x
  refine ⟨_, p, hp, y, rfl, ?_⟩
  rw [← boundaryIdeal_comap]
  exact hs.parameterSNC y

/-- Shrinking an étale witness of a crossing produces a labelled SNC boundary there, with
reduced ideal equal to the pulled-back ideal. -/
lemma _root_.AbcDConjecture.Vojta.HasNormalCrossings.exists_snc [PerfectField k]
    (π : X ⟶ Spec (.of k)) [Smooth π] (h : HasNormalCrossings I) (x : X) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧ x ∈ Set.range p ∧
      SNC (p ≫ π) (p ⁻¹' I.support) ∧
        I.comap p = vanishingIdeal (Closeds.closure (p ⁻¹' I.support)) := by
  obtain ⟨_, a, _, y, rfl, hy⟩ := h x
  obtain ⟨_, b, _, ⟨z, rfl⟩, hs, e⟩ := exists_open_snc_of_crossing (a ≫ π) hy
  have he : (b ≫ a) ⁻¹' (I.support : Set X) = b ⁻¹' ((I.comap a).support : Set _) := by
    rw [support_comap]
    rfl
  refine ⟨_, b ≫ a, inferInstance, ⟨z, rfl⟩, ?_, ?_⟩
  · rw [Category.assoc, he]
    exact hs
  · rw [comap_comp, he, e]

lemma _root_.AbcDConjecture.Vojta.HasNormalCrossings.nc [PerfectField k]
    (π : X ⟶ Spec (.of k)) [Smooth π] (h : HasNormalCrossings I) : NC π I.support := by
  intro x
  obtain ⟨_, _, hp, hx, hs, _⟩ := h.exists_snc π x
  exact ⟨_, _, hp, hx, hs⟩

lemma _root_.AbcDConjecture.Vojta.HasNormalCrossings.eq [PerfectField k]
    (π : X ⟶ Spec (.of k)) [Smooth π] (h : HasNormalCrossings I) :
    I = vanishingIdeal (Closeds.closure (I.support : Set X)) := by
  apply ext_stalk
  intro x
  obtain ⟨_, p, _, ⟨y, rfl⟩, _, e⟩ := h.exists_snc π x
  apply ideal_map_injective p y
  rw [← stalk_comap, ← stalk_comap, ← boundaryIdeal_comap, e]

variable [PerfectField k]

/-- An ideal with normal crossings is the reduced ideal of a labelled NC boundary. -/
theorem parameterNC_iff (π : X ⟶ Spec (.of k)) [Smooth π] :
    HasNormalCrossings I ↔
      NC π I.support ∧ I = vanishingIdeal (Closeds.closure (I.support : Set X)) :=
  ⟨fun h => ⟨h.nc π, h.eq π⟩, fun ⟨h, e⟩ => e.symm ▸ h.parameterNC⟩

/-- The labelled NC condition on a closed set agrees with the NC condition on its reduced ideal.
-/
theorem nc_iff_parameterNC [Smooth π] :
    NC π D ↔ IsClosed D ∧ HasNormalCrossings (vanishingIdeal (Closeds.closure D)) := by
  refine ⟨fun h => ⟨h.isClosed, h.parameterNC⟩, fun ⟨hD, h⟩ => ?_⟩
  simpa only [coe_support_boundaryIdeal, hD.closure_eq] using h.nc π

/-- The labelled SNC condition includes smoothness as well as the stalkwise crossing condition. -/
theorem snc_iff_smooth_isClosed_hasSimpleNormalCrossings [CompactSpace X] :
    SNC π D ↔
      Smooth π ∧ IsClosed D ∧ HasSimpleNormalCrossings (vanishingIdeal (Closeds.closure D)) := by
  refine ⟨fun h => ⟨h.smooth, h.isClosed, h.parameterSNC⟩, ?_⟩
  rintro ⟨hs, hD, h⟩
  exact snc_iff_localParameters.mpr ⟨hs, hD, (parameterSNC_iff_local π).mp h⟩

theorem snc_iff_parameterSNC [Smooth π] [CompactSpace X] :
    SNC π D ↔ IsClosed D ∧ HasSimpleNormalCrossings (vanishingIdeal (Closeds.closure D)) := by
  rw [snc_iff_smooth_isClosed_hasSimpleNormalCrossings, and_iff_right (inferInstance : Smooth π)]

/-- An ideal with simple normal crossings is the reduced ideal of a labelled SNC boundary. -/
theorem parameterSNC_iff (π : X ⟶ Spec (.of k)) [Smooth π] [CompactSpace X] :
    HasSimpleNormalCrossings I ↔
      SNC π I.support ∧ I = vanishingIdeal (Closeds.closure (I.support : Set X)) := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => e.symm ▸ h.parameterSNC⟩
  have e := h.parameterNC.eq π
  exact ⟨snc_iff_parameterSNC.mpr ⟨I.support.isClosed, e ▸ h⟩, e⟩

end AbcDConjecture.Vojta.Geometry
