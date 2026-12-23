/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Marking.GenericInclusions
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Marking a projective model over a curve
-/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta.Geometry

/-- A projective pair of log general type over a curve's function field has a
projective model whose marked total space is geometrically integral and of log general
 type over the constant field, and whose generic boundary is the prescribed one. -/
def TotalSpaceMarking : Prop :=
  ∀ {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K]
    {C : Scheme.{0}} [IsIntegral C] (c : C ⟶ Spec (.of k)) [GeometricallyIntegral c]
    [SmoothOfRelativeDimension 1 c], Projective c →
    ∀ {i : Spec (.of K) ⟶ C}, IsGenericInclusion i →
      ∀ {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [GeometricallyIntegral p], Projective p →
        ∀ {D : Set X}, IsClosed D → D ≠ Set.univ → Pair p D →
          ∃ (Z : Scheme.{0}) (π : Z ⟶ C) (j : X ⟶ Z) (B : Set Z),
            Projective π ∧ GeometricallyIntegral (π ≫ c) ∧ IsDominant j ∧
              IsPullback j p π i ∧ IsClosed B ∧ B ≠ Set.univ ∧ j ⁻¹' B = D ∧ Pair (π ≫ c) B

end AbcDConjecture.Vojta.Geometry
