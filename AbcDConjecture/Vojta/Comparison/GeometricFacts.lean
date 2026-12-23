/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Vojta.Comparison.Numerical
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Exceptional.Comparison
import AbcDConjecture.Vojta.Geometry.Exceptional.GeometricFacts
import AbcDConjecture.Vojta.Geometry.Exceptional.Properties
import AbcDConjecture.Vojta.Geometry.Exceptional.Valid
import AbcDConjecture.Vojta.Geometry.Numerical.GeometricThreshold

/-!
# Geometry of projective pairs in the sheaf formulation

The framed exceptional locus agrees with the native locus. The exceptional locus theorem
therefore supplies the geometric fields, while the numerical threshold theorem already
establishes the infimum and supremum properties in the native formulation.
-/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta.Comparison

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  {π : X ⟶ Spec (.of k)} [GeometricallyIntegral π] {D : Set X}

/-- The native exceptional locus is proper, closed, contains the boundary, and pulls back
 to the exceptional union over any algebraically closed extension. The native threshold
 has all four numerical properties for any ample line on a positive-dimensional pair. -/
public theorem pairFacts (hπ : Projective π) (hD : IsClosed D) (hne : D ≠ Set.univ)
    (hp : Pair π D) : PairFacts π D := by
  have := (projective_iff π).mp hπ
  have props := (Geometry.exceptional_valid π hD hne).props ((logGeneralTypePair_iff π hD).mp hp)
  exact {
    closed := (exceptionalLocus_closed_ne_univ hD hne hp).1
    ne_univ := (exceptionalLocus_closed_ne_univ hD hne hp).2
    subset := by rw [exceptionalLocus_eq π hD]; exact props.subset
    geometric sq := preimage_exceptionalLocus_eq_exceptionalUnion hD hne hp sq
    tau_valid _ hH ha hdim := Geometry.Numerical.tau_valid hπ hD hne hp hH ha hdim }

end AbcDConjecture.Vojta.Comparison
