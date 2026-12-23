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
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Basic
import AbcDConjecture.Transcendence.Geo.Ideal.Dense
import AbcDConjecture.Transcendence.Geo.Smooth.SNCBasic
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Closure
import Mathlib.Topology.Continuous

/-!
# Basic operations with normal crossings boundaries

Simple normal crossings boundaries are closed and stable under base change and smooth
precomposition. Étale charts transfer these properties to normal crossings boundaries.
-/

public section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace AbcDConjecture.Vojta.Geometry

open Scheme.IdealSheafData

variable {X Y S T : Scheme.{0}} {f : X ⟶ S} {D : Set X}

/-- The structural morphism of a simple normal crossings boundary is smooth. -/
lemma SNC.smooth (h : SNC f D) : Smooth f :=
  have ⟨_, _, hs, _⟩ := h
  hs.smooth

/-- A simple normal crossings boundary has normal crossings. -/
lemma SNC.nc (h : SNC f D) : NC f D := by
  intro x
  refine ⟨_, 𝟙 X, inferInstance, ⟨x, rfl⟩, ?_⟩
  rwa [Category.id_comp]

/-- The empty boundary of a smooth morphism has simple normal crossings. -/
lemma snc_empty (f : X ⟶ S) [Smooth f] : SNC f ∅ := by
  refine ⟨Empty, Empty.elim,
    AbcDConjecture.AlgebraicGeometry.Scheme.Hom.snc_empty.mpr inferInstance, ?_⟩
  simp

/-- The empty boundary of a smooth morphism has normal crossings. -/
lemma nc_empty (f : X ⟶ S) [Smooth f] : NC f ∅ :=
  (snc_empty f).nc

private lemma eq_iUnion {ι : Type} {I : ι → X.IdealSheafData}
    (h : ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support) :
    D = ⋃ i, ((I i).support : Set X) :=
  Set.ext fun x ↦ (h x).trans Set.mem_iUnion.symm

/-- A simple normal crossings boundary is a finite union of closed supports. -/
lemma SNC.isClosed (h : SNC f D) : IsClosed D := by
  obtain ⟨ι, I, hs, hD⟩ := h
  have := hs.finite
  rw [eq_iUnion hD]
  exact isClosed_iUnion_of_finite fun i ↦ (I i).support.isClosed

/-- The complement of a simple normal crossings boundary is dense. -/
lemma SNC.dense_compl (h : SNC f D) : Dense Dᶜ := by
  obtain ⟨ι, I, hs, hD⟩ := h
  have := hs.finite
  rw [eq_iUnion hD, Set.compl_iUnion]
  apply Set.Finite.dense_sInter (Set.finite_range _)
  · rintro _ ⟨i, rfl⟩
    exact (I i).support.isClosed.isOpen_compl
  · rintro _ ⟨i, rfl⟩
    exact (hs.isCartier i).dense_compl

/-- Closedness of a normal crossings boundary descends from its étale charts. -/
lemma NC.isClosed (h : NC f D) : IsClosed D := by
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr ?_)
  intro x hx
  obtain ⟨Y, p, hp, ⟨y, rfl⟩, hs⟩ := h x
  refine ⟨p '' (p ⁻¹' D)ᶜ, ?_, p.isOpenMap _ hs.isClosed.isOpen_compl, ⟨y, hx, rfl⟩⟩
  exact Set.image_subset_iff.mpr Set.Subset.rfl

/-- Density of the complement descends from the étale charts of a normal crossings boundary. -/
lemma NC.dense_compl (h : NC f D) : Dense Dᶜ := by
  intro x
  obtain ⟨Y, p, hp, ⟨y, rfl⟩, hs⟩ := h x
  exact closure_mono (Set.image_subset_iff.mpr Set.Subset.rfl)
    (p.continuous.range_subset_closure_image_dense hs.dense_compl ⟨y, rfl⟩)

/-- Membership in the support of a pulled-back ideal is tested at the image point. -/
lemma mem_support_comap (I : X.IdealSheafData) (p : Y ⟶ X) (y : Y) :
    y ∈ (I.comap p).support ↔ p y ∈ I.support := by
  rw [support_comap]
  rfl

/-- A presentation of the boundary as a union of supports pulls back componentwise. -/
lemma supports_comap {ι : Type} {I : ι → X.IdealSheafData}
    (h : ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support) (p : Y ⟶ X) :
    ∀ y, y ∈ p ⁻¹' D ↔ ∃ i, y ∈ ((I i).comap p).support := by
  simpa only [mem_support_comap, Set.mem_preimage] using fun y ↦ h (p y)

/-- Simple normal crossings are stable under base change. -/
lemma SNC.baseChange {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}
    (sq : IsPullback p g f q) (h : SNC f D) : SNC g (p ⁻¹' D) := by
  obtain ⟨_, _, hs, hD⟩ := h
  exact ⟨_, _, hs.baseChange sq, supports_comap hD p⟩

/-- Simple normal crossings are preserved by smooth precomposition. -/
lemma SNC.precomp (h : SNC f D) (p : Y ⟶ X) [Smooth p] :
    SNC (p ≫ f) (p ⁻¹' D) := by
  obtain ⟨_, _, hs, hD⟩ := h
  exact ⟨_, _, hs.precomp p, supports_comap hD p⟩

/-- For a composite, the union of the source boundary and the pullback of the base boundary
has simple normal crossings. -/
lemma SNC.comp {g : S ⟶ T} {E : Set S}
    (h : SNC f D) (h' : SNC g E) : SNC (f ≫ g) (D ∪ f ⁻¹' E) := by
  obtain ⟨_, _, hs, hD⟩ := h
  obtain ⟨_, _, ht, hE⟩ := h'
  refine ⟨_, _, hs.comp ht, ?_⟩
  intro x
  rw [Set.mem_union, hD, supports_comap hE, Sum.exists, or_comm]
  rfl

private lemma preimage_eq {U : Scheme.{0}} (i : U ⟶ X) (p : Y ⟶ X) (D : Set X) :
    pullback.snd i p ⁻¹' (p ⁻¹' D) = pullback.fst i p ⁻¹' (i ⁻¹' D) := by
  change (pullback.snd i p ≫ p) ⁻¹' D = _
  rw [← pullback.condition]
  rfl

/-- Pulling back the étale charts shows that normal crossings are stable under base change. -/
lemma NC.baseChange {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}
    (sq : IsPullback p g f q) (h : NC f D) : NC g (p ⁻¹' D) := by
  intro y
  obtain ⟨U, i, hi, ⟨u, e⟩, hs⟩ := h (p y)
  obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback u y e
  refine ⟨_, pullback.snd i p, inferInstance, ⟨z, hz⟩, ?_⟩
  rw [preimage_eq]
  exact hs.baseChange ((IsPullback.of_hasPullback i p).paste_vert sq)

end AbcDConjecture.Vojta.Geometry
