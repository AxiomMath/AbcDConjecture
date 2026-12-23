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
public import AbcDConjecture.Vojta.Geometry.Lang.AdmissibleSets
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Defs.Basic

/-!
# Lang finiteness over finitely generated fields

The induction statement is for arbitrary projective schemes; the number-field hypothesis concerns
only positive-dimensional, geometrically integral pairs of log general type.
-/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry (Sp)

namespace AbcDConjecture.Vojta.Geometry.Lang

/-- The strengthened Lang finiteness statement for admissible sets on projective schemes over `K`,
without an integrality or log general type hypothesis on the ambient scheme. -/
def Finiteness (K : Type) [Field K] : Prop :=
  ∀ {X : Scheme.{0}} (p : X ⟶ Sp K), Projective p →
    ∀ {D : Set X}, IsClosed D → ∀ {P : Set (Sp K ⟶ X)},
      Admissible p D P → (∀ x ∈ P, ∀ z, x z ∉ exceptionalLocus p D) → P.Finite

/-- The number-field finiteness input on positive-dimensional, geometrically integral projective
pairs of log general type with proper closed boundary. -/
def NumberFieldFiniteness : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} (p : X ⟶ Sp K)
    [GeometricallyIntegral p] [Nontrivial X], Projective p →
    ∀ {D : Set X}, IsClosed D → D ≠ Set.univ → Pair p D → ∀ {P : Set (Sp K ⟶ X)},
      Admissible p D P → (∀ x ∈ P, ∀ z, x z ∉ exceptionalLocus p D) → P.Finite

end AbcDConjecture.Vojta.Geometry.Lang
