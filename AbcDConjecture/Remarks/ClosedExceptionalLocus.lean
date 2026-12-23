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

/-! # Strong Bombieri–Lang finiteness with a proper closed exceptional locus -/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Remarks

/-- Strong Bombieri–Lang finiteness together with proper closedness of the
exceptional locus of a geometrically integral projective variety of general type over
a number field. -/
@[expose]
public def StrongBombieriLangWithClosedExceptionalLocus : Prop :=
  Vojta.StrongBombieriLang ∧ ∀ {k : Type} [Field k] [NumberField k]
    {X : Scheme.{0}} (π : X ⟶ Spec (.of k)) [GeometricallyIntegral π],
    Vojta.Projective π → Vojta.Pair π ∅ →
      IsClosed (Vojta.exceptionalLocus π ∅) ∧ Vojta.exceptionalLocus π ∅ ≠ Set.univ

end AbcDConjecture.Remarks
