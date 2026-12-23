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
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Vojta.Geometry.Birational.Morphism
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Log resolutions
-/

public section

open _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta.Geometry

variable {k : Type} [Field k] {X Y : Scheme.{0}}

/-- A projective integral birational model on which the inverse image of the boundary
has simple normal crossings. The SNC condition includes smoothness over the base field. -/
structure Resolves (π : X ⟶ Sp k) (D : Set X) (f : Y ⟶ X) : Prop where
  /-- The resolving scheme is integral. -/
  integral : IsIntegral Y
  /-- The resolving scheme is projective over the base field. -/
  projective : IsProjective (f ≫ π)
  /-- The resolution morphism is birational. -/
  birat : Birat f
  /-- The inverse image of the boundary has simple normal crossings over the base field. -/
  snc : SNC (f ≫ π) (f ⁻¹' D)

end AbcDConjecture.Vojta.Geometry
