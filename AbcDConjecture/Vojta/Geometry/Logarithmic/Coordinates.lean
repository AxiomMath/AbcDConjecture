/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# The local normal-crossings condition in coordinates
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace AbcDConjecture.Vojta.Geometry

variable {X S : Scheme.{0}}

/-- Étale coordinates identifying the boundary with the inverse image of a union of
coordinate hyperplanes. -/
structure CrossingChart (f : X ⟶ S) (D : Set X) {ι : Type}
    (a : X ⟶ 𝔸(ι; S)) (J : Set ι) : Prop where
  /-- There are finitely many coordinates. -/
  finite : Finite ι
  /-- The coordinate map is étale. -/
  etale : Etale a
  /-- The coordinate map lies over the base. -/
  over : a ≫ 𝔸(ι; S) ↘ S = f
  /-- A point lies on the boundary exactly when one of the selected coordinates vanishes. -/
  mem_iff : ∀ x, x ∈ D ↔ ∃ i ∈ J, a x ∉ 𝔸(ι; S).basicOpen (AffineSpace.coord S i)

/-- Étale locally the set is a union of coordinate hyperplanes. -/
def EtaleLocallyCrossing (f : X ⟶ S) (D : Set X) : Prop :=
  ∀ x : X, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧ x ∈ Set.range p ∧
    ∃ (ι : Type) (a : Y ⟶ 𝔸(ι; S)) (J : Set ι), CrossingChart (p ≫ f) (p ⁻¹' D) a J

/-- Zariski locally the set is a union of coordinate hyperplanes. -/
def ZariskiLocallyCrossing (f : X ⟶ S) (D : Set X) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    ∃ (ι : Type) (a : U.toScheme ⟶ 𝔸(ι; S)) (J : Set ι),
      CrossingChart (U.ι ≫ f) (U.ι ⁻¹' D) a J

end AbcDConjecture.Vojta.Geometry
