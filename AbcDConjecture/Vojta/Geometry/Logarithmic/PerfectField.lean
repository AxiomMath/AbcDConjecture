/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Ideal.Defs
public import AbcDConjecture.Transcendence.Geo.Smooth.Regular
public import AbcDConjecture.Transcendence.Geo.SmoothCharts
public import AbcDConjecture.Vojta.Geometry.Logarithmic.Coordinates
public import AbcDConjecture.Vojta.Geometry.Logarithmic.LocalGenerator
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Sets.Closeds
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Ideal.Decompose
import AbcDConjecture.Transcendence.Geo.Proj.UnitOpen
import AbcDConjecture.Transcendence.Geo.Smooth.Affine
import AbcDConjecture.Transcendence.Geo.Smooth.Basic
import AbcDConjecture.Transcendence.Geo.Smooth.DimensionSmooth
import AbcDConjecture.Vojta.Geometry.Logarithmic.AffineChart
import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
import AbcDConjecture.Vojta.Geometry.Logarithmic.Chart
import AbcDConjecture.Vojta.Geometry.Logarithmic.Reduced
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# SNC over a perfect field

Over a perfect field, on a quasi-compact smooth scheme, the local parameter-product and
étale coordinate-chart descriptions are equivalent to a global SNC labelling. The passage
from local parameters to labels uses `SmoothID.local_iff_labels`.
-/

@[expose] public section

open AbcDConjecture CategoryTheory _root_.AlgebraicGeometry TopologicalSpace
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData
open _root_.AlgebraicGeometry.Scheme.IdealSheafData
open AbcDConjecture.Transcendence.Geo.SmoothID (localParameters local_iff_labels)

namespace AbcDConjecture.Vojta.Geometry

variable {X Y S : Scheme.{0}} {D : Set X} {f : X ⟶ S}

section

variable {ι : Type} [Fintype ι]

lemma IsLogChart.of_open (p : Y ⟶ X) [IsOpenImmersion p] {y : Y}
    {z : ι → X.presheaf.stalk (p y)}
    (h : IsLogChart (p ≫ f) (p ⁻¹' D) y ((p.stalkMap y).hom ∘ z)) :
    IsLogChart f D (p y) z := by
  constructor
  · exact (chart_iff_open p y z).mpr h.chart
  · apply ideal_map_injective p y
    rw [← stalk_comap, ← boundaryIdeal_comap, h.eqn,
      Ideal.map_span, Set.image_singleton, map_prod]
    rfl

lemma exists_logChart_of_open (p : Y ⟶ X) [IsOpenImmersion p] {y : Y}
    {w : ι → Y.presheaf.stalk y}
    (h : IsLogChart (p ≫ f) (p ⁻¹' D) y w) :
    ∃ z : ι → X.presheaf.stalk (p y), IsLogChart f D (p y) z := by
  choose z e using fun i => (p.bijective_mapOs y).surjective (w i)
  exact ⟨z, IsLogChart.of_open p ((show (p.stalkMap y).hom ∘ z = w from funext e).symm ▸ h)⟩

open _root_.IsLocalRing AbcDConjecture.IsLocalRing

/-- The nonunit coordinates of a log chart are independent cotangent parameters. -/
lemma IsLogChart.parameters {x : X} {z : ι → X.presheaf.stalk x} (h : IsLogChart f D x z) :
    ∃ (n : ℕ) (t : Fin n → maximalIdeal (X.presheaf.stalk x)),
      LinearIndependent (ResidueField (X.presheaf.stalk x)) (fun i => jet _ (t i)) ∧
        (vanishingIdeal (Closeds.closure D)).stalk x = Ideal.span {∏ i, (t i).val} := by
  classical
  let p := fun i => ¬ IsUnit (z i)
  let e := (Fintype.equivFin {i // p i}).symm
  let t := fun i => (⟨z (e i), (e i).prop⟩ : maximalIdeal (X.presheaf.stalk x))
  refine ⟨_, t, (h.chart.coord.restrict
    (Subtype.val_injective.comp e.injective)).linearIndependent_jet t, ?_⟩
  have hu : IsUnit (∏ i : {i // ¬ p i}, z i) :=
    Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one fun i _ => not_not.mp i.prop
  rw [h.eqn, ← Fintype.prod_subtype_mul_prod_subtype p z,
    Ideal.span_singleton_mul_right_unit hu, ← e.prod_comp (fun i => z i)]

end

lemma ZariskiLocallyCrossing.exists_logChart [IsReduced S]
    (h : ZariskiLocallyCrossing f D) (x : X) :
    ∃ (n : ℕ) (z : Fin n → X.presheaf.stalk x), IsLogChart f D x z := by
  obtain ⟨U, hx, _, _, _, ha⟩ := h x
  obtain ⟨z, hz⟩ := ha.snc.exists_logChart ⟨x, hx⟩ rfl
  exact ⟨_, exists_logChart_of_open U.ι hz⟩

variable {k : Type} [Field k] [PerfectField k] {π : X ⟶ Spec (.of k)} [CompactSpace X]

/-- A labelled SNC boundary is exactly a closed reduced boundary locally cut out by
products of independent cotangent parameters on a smooth scheme. -/
theorem snc_iff_localParameters :
    SNC π D ↔ Smooth π ∧ IsClosed D ∧ localParameters (vanishingIdeal (Closeds.closure D)) := by
  constructor
  · intro h
    refine ⟨h.smooth, h.isClosed, ?_⟩
    intro x
    obtain ⟨_, hz⟩ := h.exists_logChart x rfl
    exact hz.parameters
  · rintro ⟨_, hD, hp⟩
    obtain ⟨_, _, hs, e⟩ := (local_iff_labels π _).mp hp
    refine ⟨_, _, hs, fun x => ?_⟩
    rw [← mem_support_boundaryIdeal hD, e]
    simp only [mem_support_prod, Finset.mem_univ, true_and]

/-- For a closed boundary, having a log chart at every point is equivalent to SNC. -/
theorem snc_iff_logChart :
    SNC π D ↔ IsClosed D ∧
      ∀ x : X, ∃ (n : ℕ) (z : Fin n → X.presheaf.stalk x), IsLogChart π D x z := by
  refine ⟨fun h => ⟨h.isClosed, fun x => ⟨_, h.exists_logChart x rfl⟩⟩, ?_⟩
  rintro ⟨hD, h⟩
  choose n z hz using h
  exact snc_iff_localParameters.mpr
    ⟨smooth_iff_forall_smoothAt.mpr (fun x => (hz x).chart.coord.smoothAt),
      hD, fun x => (hz x).parameters⟩

/-- The coordinate-hyperplane description on Zariski neighborhoods characterizes SNC. -/
theorem snc_iff_zariskiLocallyCrossing :
    SNC π D ↔ ZariskiLocallyCrossing π D :=
  ⟨SNC.zariskiLocallyCrossing, fun h =>
    snc_iff_logChart.mpr ⟨h.etale.nc.isClosed, h.exists_logChart⟩⟩

end AbcDConjecture.Vojta.Geometry
