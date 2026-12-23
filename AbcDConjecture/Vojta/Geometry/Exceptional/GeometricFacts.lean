/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionComparison
import AbcDConjecture.Vojta.Geometry.Exceptional.Comparison
import AbcDConjecture.Vojta.Geometry.Exceptional.Properties
import AbcDConjecture.Vojta.Geometry.Exceptional.ResolutionIndependence
import AbcDConjecture.Vojta.Geometry.Exceptional.Valid

/-!
# Log general type and the exceptional locus in the sheaf formulation

Resolution independence, field extension, and proper closedness of the exceptional locus
transfer from framed log canonical lines via the comparison theorems. The results here
require neither a numerical slope threshold nor a `Setup`.
-/

open _root_.AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry (IsProjective)

namespace AbcDConjecture.Vojta.Comparison

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  {π : X ⟶ Spec (.of k)} [IsProjective π] [GeometricallyIntegral π] {D : Set X}

/-- A projective pair is of log general type over the ground field exactly when it is so over
its algebraic closure. -/
public theorem pair_iff_generalType (hD : IsClosed D) (hne : D ≠ Set.univ) :
    Pair π D ↔ GeneralType π D := by
  rw [logGeneralTypePair_iff π hD, generalType_iff π hD]
  exact (Geometry.exceptional_valid π hD hne).geom_iff

/-- The descended exceptional locus of a pair of log general type is a proper closed subset. -/
public theorem exceptionalLocus_closed_ne_univ (hD : IsClosed D) (hne : D ≠ Set.univ)
    (hp : Pair π D) : IsClosed (exceptionalLocus π D) ∧ exceptionalLocus π D ≠ Set.univ := by
  have props := (Geometry.exceptional_valid π hD hne).props ((logGeneralTypePair_iff π hD).mp hp)
  rw [exceptionalLocus_eq π hD]
  exact ⟨props.closed, props.ne_univ⟩

/-- Over any algebraically closed extension, the inverse image of the descended exceptional
locus is the boundary together with the positive-dimensional subvarieties that fail the
log general type test there. -/
public theorem preimage_exceptionalLocus_eq_exceptionalUnion {K : Type} [Field K] [IsAlgClosed K]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (.of K)} {q : Y ⟶ X} {i : Spec (.of K) ⟶ Spec (.of k)}
    (hD : IsClosed D) (hne : D ≠ Set.univ) (hp : Pair π D) (sq : IsPullback q p π i) :
    q ⁻¹' exceptionalLocus π D = exceptionalUnion p (q ⁻¹' D) := by
  have : CharZero K := Geometry.CanonicalSpec.charZero i
  have props := (Geometry.exceptional_valid π hD hne).props ((logGeneralTypePair_iff π hD).mp hp)
  rw [exceptionalLocus_eq π hD, exceptionalUnion_eq p (hD.preimage q.continuous)]
  exact props.baseChange_algClosed sq

end AbcDConjecture.Vojta.Comparison
