/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Comparison.Presentation
public import AbcDConjecture.Vojta.Geometry.Height.WeilHeight
public import AbcDConjecture.Vojta.Statements

/-!
# The open height inequality for points over their residue field

The exceptional locus and slope are computed from the geometric pair and the actual sheaf
on `X`. A presentation of the reference sheaf permits the use of a Weil height on scheme
points. For a monic point the value field is its residue field, so the bound uses the relative
degree of that very field, its absolute normalized log discriminant, and the original model.
-/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)

namespace AbcDConjecture.Vojta.Geometry

/-- The bounded-degree height inequality on the complement of the geometric exceptional
locus, evaluated on points over their fields of definition. -/
@[expose] public def ClosedPointOpenHeightBound : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Spec (.of K)) (_ : Projective π) [GeometricallyIntegral π]
    (_ : 0 < topologicalKrullDim X)
    (D : Set X) (_ : IsClosed D) (_ : D ≠ Set.univ) (_ : Pair π D)
    (H : X.Modules) (A : Line X) (_ : Comparison.Represents A H) (_ : Ample H)
    (hH : X → ℝ) (_ : IsWeil A hH) (M : CountingModel π)
    (r : ℕ) (_ : 1 ≤ r) (c : ℝ) (_ : 0 < c) (_ : c < slopeThreshold π D H),
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] [Algebra K F]
      (x : Pt π F) [Mono x.val], x.val (IsLocalRing.closedPoint F) ∉ exceptionalLocus π D →
        Module.finrank K F ≤ r → c * hH (x.val (IsLocalRing.closedPoint F)) ≤
          normalizedLogDiscriminant F + count M D x + C

end AbcDConjecture.Vojta.Geometry
