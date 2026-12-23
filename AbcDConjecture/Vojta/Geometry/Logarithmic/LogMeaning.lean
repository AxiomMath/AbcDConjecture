/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Geometry.Logarithmic.BoundaryLine
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.Coordinates
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Sets.Closeds
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Vojta.Geometry.Logarithmic.AffineChart
import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
import AbcDConjecture.Vojta.Geometry.Logarithmic.BundleCriterion
import AbcDConjecture.Vojta.Geometry.Logarithmic.CrossingsDescent
import AbcDConjecture.Vojta.Geometry.Logarithmic.ParameterComparison
import AbcDConjecture.Vojta.Geometry.Logarithmic.PerfectField
import AbcDConjecture.Vojta.Geometry.Logarithmic.Reduced
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import Mathlib.Algebra.CharP.Algebra
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Meaning of crossings and bundles on proper integral schemes

Labelled crossings agree with the criteria by regular parameters and by coordinates. Normal
crossings descend along algebraic extensions in characteristic zero, including for the actual
ideal, not just for its support. The boundary and canonical lines satisfy the corresponding
sheaf-theoretic characterizations.
-/

open _root_.AlgebraicGeometry CategoryTheory AbcDConjecture.Transcendence
open _root_.AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal support_comap)
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData (ext_stalk stalk_comap)
open TopologicalSpace (Closeds)

namespace AbcDConjecture.Vojta.Geometry

namespace BoundaryProperties

variable {X : Scheme.{0}} {k : Type} [Field k]

/-- Characterizations of crossings, and of the boundary and canonical lines. -/
public structure Facts (π : X ⟶ Spec (.of k)) : Prop where
  /-- Labelled simple normal crossings are characterized by smoothness and the reduced ideal. -/
  snc (D : Set X) : SNC π D ↔
    Smooth π ∧ IsClosed D ∧ HasSimpleNormalCrossings (vanishingIdeal (Closeds.closure D))
  /-- Labelled normal crossings are characterized by closedness and the reduced ideal. -/
  nc [Smooth π] (D : Set X) : NC π D ↔
    IsClosed D ∧ HasNormalCrossings (vanishingIdeal (Closeds.closure D))
  /-- A simple crossing ideal is the reduced ideal of a labelled SNC boundary. -/
  sncIdeal [Smooth π] (I : X.IdealSheafData) : HasSimpleNormalCrossings I ↔
    SNC π I.support ∧ I = vanishingIdeal (Closeds.closure (I.support : Set X))
  /-- A normal crossing ideal is the reduced ideal of a labelled NC boundary. -/
  ncIdeal [Smooth π] (I : X.IdealSheafData) : HasNormalCrossings I ↔
    NC π I.support ∧ I = vanishingIdeal (Closeds.closure (I.support : Set X))
  /-- Normal crossings admit étale coordinates, and simple crossings admit Zariski coordinates. -/
  coordinates (D : Set X) :
    (NC π D ↔ EtaleLocallyCrossing π D) ∧ (SNC π D ↔ ZariskiLocallyCrossing π D)
  /-- Both formulations of normal crossings ascend and descend along algebraic extensions. -/
  geometric [Smooth π] {K : Type} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
      {X' : Scheme.{0}} {p : X' ⟶ X} {π' : X' ⟶ Spec (.of K)} :
    IsPullback p π' π (Spec.algebraMap k K) →
    (∀ D, NC π D ↔ NC π' (p ⁻¹' D)) ∧
      ∀ I : X.IdealSheafData, HasNormalCrossings I ↔ HasNormalCrossings (I.comap p)
  /-- A simple normal crossings boundary is normal crossings. -/
  subset (D : Set X) : SNC π D → NC π D
  /-- The empty boundary is SNC and its log canonical line is the canonical line. -/
  empty [Smooth π] : SNC π ∅ ∧ (logCanonical π ∅).Isomorphic (Geometry.canonical π)
  /-- The reduced NC boundary ideal is cut out by the realized boundary line. -/
  divisor (D : Set X) : NC π D →
    let I := vanishingIdeal (Closeds.closure D)
    (I.support : Set X) = D ∧ IsReduced I.subscheme ∧ LineOf I (Bridge.sheaf (boundaryLine D))
  /-- The canonical line is the top exterior power of the sheaf of differentials, whose rank is
  the dimension of the scheme. -/
  canonical [Smooth π] :
    ∃ (n : ℕ) (M : X.Modules), topologicalKrullDim X = n ∧ IsKaehlerDifferentialSheaf π M ∧
      IsLocallyFreeOfRank M n ∧ IsExteriorPower M (Bridge.sheaf (Geometry.canonical π)) n

/-- On a proper integral scheme in characteristic zero, the labelled, intrinsic, and coordinate
formulations of the boundary agree, as do the concrete and sheaf-theoretic bundle constructions. -/
public lemma facts [CharZero k] [IsIntegral X] [CompactSpace X]
    (π : X ⟶ Spec (.of k)) [IsProper π] : Facts π where
  snc _ := snc_iff_smooth_isClosed_hasSimpleNormalCrossings
  nc _ := nc_iff_parameterNC
  sncIdeal _ := parameterSNC_iff π
  ncIdeal _ := parameterNC_iff π
  coordinates _ := ⟨nc_iff_etaleLocallyCrossing, snc_iff_zariskiLocallyCrossing⟩
  geometric := by
    intro _ K _ _ _ X' p π' sq
    refine ⟨nc_iff_baseChange sq, fun I ↦ ?_⟩
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    have : Smooth π' := MorphismProperty.of_isPullback (P := @Smooth) sq ‹Smooth π›
    have hs : ((I.comap p).support : Set X') = p ⁻¹' (I.support : Set X) := by
      rw [support_comap]
      rfl
    rw [parameterNC_iff π, parameterNC_iff π', hs, ← nc_iff_baseChange sq]
    refine and_congr_right fun h ↦ ?_
    rw [h.boundaryIdeal_baseChange sq]
    refine ⟨congrArg (fun J : X.IdealSheafData ↦ J.comap p), fun e ↦ ext_stalk fun x ↦ ?_⟩
    have : Surjective (Spec.algebraMap k K) :=
      ⟨fun _ ↦ ⟨Classical.ofNonempty, Subsingleton.elim _ _⟩⟩
    have : Surjective p := MorphismProperty.of_isPullback (P := @Surjective) sq.flip inferInstance
    have : Flat p := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
    obtain ⟨y, rfl⟩ := p.surjective x
    exact ideal_map_injective p y (by rw [← stalk_comap, ← stalk_comap, e])
  subset _ := SNC.nc
  empty := ⟨snc_empty π,
    ((LineBundle.Isomorphic.refl _).mul boundaryLine_empty).trans (by rw [mul_one])⟩
  divisor _ h := divisor_of_nc h
  canonical := by
    intro
    obtain ⟨n, hn, hfree, hext⟩ := BoundaryProperties.canonical π
    exact ⟨n, _, hn, cotangent π, hfree, hext⟩

end BoundaryProperties

/-- The crossing and bundle characterizations for proper integral schemes in characteristic zero. -/
public abbrev LogMeaning : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    [IsIntegral X] (π : X ⟶ Spec (.of k)) [IsProper π], BoundaryProperties.Facts π

/-- The concrete crossings and bundle constructions satisfy `LogMeaning`. -/
public theorem logMeaning : LogMeaning := by
  intro _ _ _ _ _ π _
  have := compactSpace_of_universallyClosed π
  exact BoundaryProperties.facts π

end AbcDConjecture.Vojta.Geometry
