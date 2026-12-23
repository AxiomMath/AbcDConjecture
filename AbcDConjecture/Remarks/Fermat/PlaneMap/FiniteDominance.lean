/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Topology.KrullDimension
import AbcDConjecture.Geometry.Plane.GenericSubvariety
import AbcDConjecture.Transcendence.Geo.Scheme.Normalize
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # A finite map between curves cannot contract the source -/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Remarks.Fermat

/-- A finite morphism from a one-dimensional scheme onto its image in an irreducible curve
is surjective onto the whole curve. In fact the scheme-theoretic image still has dimension
at least one, whereas a proper closed subset of the target has smaller dimension. -/
public theorem surjective_of_finite_between_curves {X Y : Scheme.{0}} [IrreducibleSpace Y]
    (f : X ⟶ Y) [IsFinite f] (hX : topologicalKrullDim X = 1) (hY : topologicalKrullDim Y = 1) :
    Surjective f := by
  have : IsFinite (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  have : IsFinite f.toImage := IsFinite.of_comp f.toImage f.imageι
  have hsur : Surjective f.toImage := .of_universallyClosed_of_isDominant _
  have hle := AbcDConjecture.AlgebraicGeometry.Scheme.Hom.dim_le_of_locallyQuasiFinite f.toImage
  have hr : Set.range f.imageι = Set.univ := by
    by_contra h
    have hlt := Plane.dim_lt_of_proper_closed (IsClosedImmersion.isClosedEmbedding f.imageι) h hY
    rw [hX] at hle
    exact (not_le_of_gt hlt) hle
  rw [← f.toImage_imageι]
  exact ⟨(Set.range_eq_univ.mp hr).comp hsur.1⟩

end AbcDConjecture.Remarks.Fermat
