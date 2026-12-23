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
public import AbcDConjecture.Vojta.Geometry.Birational.Resolution
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# Log general type and the geometric exceptional locus

The exceptional set is the image of the geometric boundary and of all positive-dimensional
closed integral subvarieties that meet its complement and are not of log general type.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open AbcDConjecture.AlgebraicGeometry (Sp)

namespace AbcDConjecture.Vojta.Geometry

variable {k : Type} [Field k] {X : Scheme.{0}}

/-- The pair is of log general type when the log canonical line on some log resolution is big. -/
def LogGeneral (π : X ⟶ Sp k) (D : Set X) : Prop :=
  ∃ (V : Scheme.{0}) (f : V ⟶ X),
    Resolves π D f ∧ Big (logCanonical (f ≫ π) (f ⁻¹' D))

/-- The union of the boundary and the positive-dimensional integral closed subvarieties
that meet its complement but are not of log general type. -/
def badUnion (π : X ⟶ Sp k) (D : Set X) : Set X :=
  D ∪ {x | ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (_ : Nontrivial Y) (i : Y ⟶ X),
    IsClosedImmersion i ∧ i ⁻¹' D ≠ Set.univ ∧
      ¬ LogGeneral (i ≫ π) (i ⁻¹' D) ∧ x ∈ Set.range i}

/-- The scheme morphism induced by the inclusion into the algebraic closure. -/
abbrev geomBase (k : Type) [Field k] : Sp (AlgebraicClosure k) ⟶ Sp k :=
  Spec.algebraMap k (AlgebraicClosure k)

/-- The scheme after extending scalars to the algebraic closure. -/
abbrev geom (π : X ⟶ Sp k) : Scheme.{0} := pullback π (geomBase k)

/-- The projection from the geometric scheme to the original scheme. -/
abbrev geomProj (π : X ⟶ Sp k) : geom π ⟶ X := pullback.fst _ _

/-- The structure morphism over the algebraic closure. -/
abbrev geomπ (π : X ⟶ Sp k) : geom π ⟶ Sp (AlgebraicClosure k) := pullback.snd _ _

/-- The pair after extension to the algebraic closure is of log general type. -/
def GeomLogGeneral (π : X ⟶ Sp k) (D : Set X) : Prop :=
  LogGeneral (geomπ π) (geomProj π ⁻¹' D)

/-- The geometric exceptional locus descended to the original scheme by taking its image. -/
def exceptional (π : X ⟶ Sp k) (D : Set X) : Set X :=
  geomProj π '' badUnion (geomπ π) (geomProj π ⁻¹' D)

end AbcDConjecture.Vojta.Geometry
