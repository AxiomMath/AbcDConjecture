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
public import AbcDConjecture.Transcendence.Geo.Proj.Ample
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Geometry.Birational.Resolution
public import AbcDConjecture.Vojta.Geometry.Exceptional.Framed.LogGeneralType
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Properties of the geometric exceptional locus

The geometric exceptional locus is proper and closed, is compatible with base change and changes of
resolution, and admits a uniform slope bound.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry (Sp IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap)
open AbcDConjecture.Transcendence.LineBundle (IsAmple)

namespace AbcDConjecture.Vojta.Geometry

/-- Properties of the exceptional locus for pairs of log general type. -/
structure ExceptionalProperties {k : Type} [Field k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) (D : Set X) : Prop where
  closed : IsClosed (exceptional π D)
  ne_univ : exceptional π D ≠ Set.univ
  subset : D ⊆ exceptional π D
  /-- Formation of the exceptional locus commutes with every field extension. -/
  baseChange {K : Type} [Field K] {Y : Scheme.{0}} {p : Y ⟶ Sp K} {q : Y ⟶ X}
      {i : Sp K ⟶ Sp k} (h : IsPullback q p π i) :
      q ⁻¹' exceptional π D = exceptional p (q ⁻¹' D)
  /-- Over an algebraically closed field the pullback is the union defining the geometric locus. -/
  baseChange_algClosed {K : Type} [Field K] [IsAlgClosed K]
      {Y : Scheme.{0}} {p : Y ⟶ Sp K} {q : Y ⟶ X}
      {i : Sp K ⟶ Sp k} (h : IsPullback q p π i) :
      q ⁻¹' exceptional π D = badUnion p (q ⁻¹' D)
  eq_badUnion [IsAlgClosed k] : exceptional π D = badUnion π D
  /-- The uniform divisor bound, expressed by Q-effectivity. -/
  slope {H : Line X} (h : IsAmple H) :
    ∃ n : ℕ, 0 < n ∧
      ∀ {Y : Scheme.{0}} (f : Y ⟶ X) [IsProjective (f ≫ π)]
        [GeometricallyIntegral (f ≫ π)] [Nontrivial Y],
        SNC (f ≫ π) (f ⁻¹' D) → Big (lineMap f H) →
        f ⁻¹' exceptional π D ≠ Set.univ →
        QEff (logCanonical (f ≫ π) (f ⁻¹' D) ^ n / lineMap f H)

/-- Log general type is independent of the log resolution and stable under field extension. -/
structure ExceptionalFacts {k : Type} [Field k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) (D : Set X) : Prop where
  geom_iff : GeomLogGeneral π D ↔ LogGeneral π D
  /-- Bigness on any particular log resolution tests geometric log general type. -/
  big_iff {V : Scheme.{0}} {f : V ⟶ X} (h : Resolves π D f) :
      Big (logCanonical (f ≫ π) (f ⁻¹' D)) ↔ GeomLogGeneral π D
  baseChange {K : Type} [Field K] {Y : Scheme.{0}} {p : Y ⟶ Sp K} {q : Y ⟶ X}
      {i : Sp K ⟶ Sp k} (h : IsPullback q p π i) :
      GeomLogGeneral p (q ⁻¹' D) ↔ GeomLogGeneral π D
  props : GeomLogGeneral π D → ExceptionalProperties π D

/-- The geometric theorem on log general type and the exceptional locus. -/
def ExceptionalLocusTheorem : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) [IsProjective π] [GeometricallyIntegral π]
    {D : Set X}, IsClosed D → D ≠ Set.univ → ExceptionalFacts π D

end AbcDConjecture.Vojta.Geometry
