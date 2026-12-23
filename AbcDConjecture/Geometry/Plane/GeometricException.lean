/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Exceptional.GeometricFacts
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Data.Set.Image
import Mathlib.Topology.Continuous

/-! # The exceptional union after extension to an algebraically closed field -/

namespace AbcDConjecture.Plane

open _root_.AlgebraicGeometry CategoryTheory Vojta

/-- Geometric closedness for §10 Input C (Input E when the boundary is empty).
Over an algebraically closed extension, the union of the boundary and the bad
positive-dimensional closed subvarieties is the inverse image of the descended exception.
In particular the union itself, not just its image on the base variety, is proper closed. -/
public theorem geometric_exception_closed_ne_univ
    {k K : Type} [Field k] [CharZero k] [Field K] [IsAlgClosed K]
    {X Y : Scheme.{0}} {π : X ⟶ Spec (.of k)} [GeometricallyIntegral π]
    (hproj : Projective π) {D : Set X} (hD : IsClosed D) (hne : D ≠ Set.univ) (hp : Pair π D)
    {p : Y ⟶ Spec (.of K)} {q : Y ⟶ X} {i : Spec (.of K) ⟶ Spec (.of k)}
    (sq : IsPullback q p π i) :
    q ⁻¹' exceptionalLocus π D = exceptionalUnion p (q ⁻¹' D) ∧
      IsClosed (exceptionalUnion p (q ⁻¹' D)) ∧ exceptionalUnion p (q ⁻¹' D) ≠ Set.univ := by
  have := (Comparison.projective_iff π).mp hproj
  have he := Comparison.preimage_exceptionalLocus_eq_exceptionalUnion hD hne hp sq
  have ⟨hcl, hproper⟩ := Comparison.exceptionalLocus_closed_ne_univ hD hne hp
  have : Surjective i := ⟨fun _ ↦ ⟨Classical.ofNonempty, Subsingleton.elim _ _⟩⟩
  have : Surjective q := MorphismProperty.of_isPullback (P := @Surjective) sq.flip inferInstance
  refine ⟨he, ?_, ?_⟩ <;> rw [← he]
  · exact hcl.preimage q.continuous
  · exact fun h ↦ hproper (q.surjective.preimage_injective h)

end AbcDConjecture.Plane
