/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Smooth.SNCDefs
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Normal crossings of a reduced boundary

In the labelled description of a simple normal crossings boundary, finitely many coordinate
divisors have union the prescribed set. The relative coordinate condition includes smoothness.
For normal crossings (not necessarily simple), the labelled description need only hold locally
in the étale topology. Both allow the empty boundary.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace AbcDConjecture.Vojta.Geometry

variable {X S : Scheme.{0}}

/-- A closed set is a simple normal crossings boundary if it is the union of a finite family
of relative coordinate divisors. -/
def SNC (f : X ⟶ S) (D : Set X) : Prop :=
  ∃ (ι : Type) (I : ι → X.IdealSheafData), AlgebraicGeometry.Scheme.Hom.SNC f I ∧
    ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support

/-- Étale locally the boundary has simple normal crossings. -/
def NC (f : X ⟶ S) (D : Set X) : Prop :=
  ∀ x : X, ∃ (Y : Scheme.{0}) (p : Y ⟶ X),
    Etale p ∧ x ∈ Set.range p ∧ SNC (p ≫ f) (p ⁻¹' D)

end AbcDConjecture.Vojta.Geometry
