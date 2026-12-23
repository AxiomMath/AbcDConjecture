/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Lang.FinitenessCriterion
public import AbcDConjecture.Vojta.Geometry.OpenHeight.ClosedPoints
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Transcendence.Geo.Point.Basic
import AbcDConjecture.Transcendence.Geo.Point.Local
import AbcDConjecture.Transcendence.Geo.Proj.Ample
import AbcDConjecture.Transcendence.Geo.Proj.AmplePowers
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Vojta.Comparison.Positivity
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
import AbcDConjecture.Vojta.Geometry.Counting.Model
import AbcDConjecture.Vojta.Geometry.Height.Center
import AbcDConjecture.Vojta.Geometry.Height.HeightAndCounting
import AbcDConjecture.Vojta.Geometry.Height.LinearSystems
import AbcDConjecture.Vojta.Geometry.Lang.AdmissibleSets
import AbcDConjecture.Vojta.Geometry.Lang.NumberFields
import AbcDConjecture.Vojta.KrullDimension
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.Basic
import Mathlib.Topology.KrullDimension

/-!
# Number-field finiteness from the open height bound

For rational points in an admissible set the degree is one, the discriminant term is fixed,
and the counting term is uniformly bounded. The open height inequality then gives a uniform
upper bound for an ample Weil height, to which Northcott finiteness applies.
-/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry (IsProjective Sp)
open AbcDConjecture.AlgebraicGeometry.Scheme (pt)

namespace AbcDConjecture.Vojta.Geometry

/-- The closed-point height bound gives Lang finiteness over number fields, provided the
geometric slope threshold of a positive-dimensional pair is positive for ample lines. -/
public theorem numberFieldFiniteness_of_heightBound (B : ClosedPointOpenHeightBound)
    (threshold_pos : ∀ {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
      (π : X ⟶ Spec (.of K)) [GeometricallyIntegral π], Projective π →
      0 < topologicalKrullDim X → ∀ {D : Set X}, IsClosed D → D ≠ Set.univ → Pair π D →
      ∀ H : X.Modules, IsLine H → Ample H → 0 < slopeThreshold π D H) :
    Lang.NumberFieldFiniteness := by
  intro K _ _ X π _ _ hproj D hD hD' hpair P hP havoid
  have : IsProjective π := (Comparison.projective_iff π).mp hproj
  have : IsProper π := IsProjective.isProper π
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have hdim : 0 < topologicalKrullDim X :=
    (nontrivial_iff_topologicalKrullDim_pos X).mp inferInstance
  obtain ⟨A, hA⟩ := IsProjective.exists_isAmple π
  have : CompactSpace X := hA.compactSpace
  let H := Bridge.sheaf A
  have hrep : Comparison.Represents A H := Comparison.represents_sheaf A
  have hH : Ample H := hrep.ample_iff.mpr hA
  obtain ⟨h, hh⟩ := exists_isWeil π A
  obtain ⟨c, hc, hct⟩ := exists_between (threshold_pos π hproj hdim hD hD' hpair H hrep.line hH)
  obtain ⟨M, _, _, _⟩ := Model.strict_model π ∅
  obtain ⟨C₁, hheight⟩ := B π hproj hdim D hD hD' hpair H A hrep hH h hh M 1 le_rfl c hc hct
  obtain ⟨C₂, hcount⟩ := M.admissible hD hP
  let C := (normalizedLogDiscriminant K + C₂ + C₁) / c
  refine ((hh.northcott (F := K) centerSpec π hA C).image pt.hom).subset ?_
  intro x hx
  have hxπ := hP.rational x hx
  let p : Pt π K := ⟨x, by
    change x ≫ π = Sp.map (RingHom.id K)
    simpa only [Sp.map_id] using hxπ⟩
  have : Mono (x ≫ π) := hxπ.symm ▸ (inferInstance : Mono (𝟙 _))
  have : Mono p.val := mono_of_mono x π
  have hbound := hheight p (havoid x hx _) (by simp)
  refine ⟨⟨p.val⟩, (le_div_iff₀' hc).mpr (hbound.trans ?_), rfl⟩
  exact add_le_add (add_le_add le_rfl (hcount p hx)) le_rfl

end AbcDConjecture.Vojta.Geometry
