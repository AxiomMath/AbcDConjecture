/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Comparison.WeilMachine
import AbcDConjecture.Vojta.Comparison.ModelChange
import AbcDConjecture.Vojta.Comparison.Reduction
import AbcDConjecture.Vojta.Comparison.Counting
import AbcDConjecture.Vojta.Comparison.WeilHeight
import AbcDConjecture.Vojta.Geometry.Height.Model
import AbcDConjecture.Vojta.Geometry.Height.Archimedean
import AbcDConjecture.Vojta.Geometry.Height.Formula
import AbcDConjecture.Vojta.Geometry.Height.Metric
import AbcDConjecture.Vojta.Geometry.Height.Center
import AbcDConjecture.Vojta.Geometry.Counting.Model
import AbcDConjecture.Vojta.Geometry.AlgebraicPoint.FieldOfDefinition

/-! # Weil heights and counting models over a number field

An integral flat model for a framed line supplies such a model for its realized sheaf.
The complex scale and the finite-place lattice comparison determine a height on scheme
points. The Weil heights on algebraic points are its bounded perturbations.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing
open AbcDConjecture.AlgebraicGeometry.Scheme (Line pt)

namespace AbcDConjecture.Vojta.Comparison

variable {X : Scheme.{0}} {k : Type} [Field k] [NumberField k] [IsIntegral X]
    {π : X ⟶ Spec (.of k)} [IsProper π] {M : X.Modules} {L : Line X}

attribute [local instance] FieldOfDefinition.num

/-- Sheaves presented by framed lines have integral flat models over the full ring of integers. -/
public theorem Represents.strict_model (r : Represents L M) (π : X ⟶ Spec (.of k)) [IsProper π] :
    ∃ m : Model π M, IsIntegral m.Y ∧ Flat m.base := by
  obtain ⟨e⟩ := r
  obtain ⟨m, hY, hflat⟩ := Geometry.LineModel.exists_strict π L
  exact ⟨modelOfRep m e, hY, hflat⟩

/-- Recognize a sheaf Weil height up to bounded distance from a genuine framed Weil height on
scheme points. No common value on conjugates is demanded of the original function. -/
public theorem Represents.weil_iff (r : Represents L M) {f : AlgPt π → ℝ} : Weil M f ↔
    ∃ g : X → ℝ, Geometry.IsWeil L g ∧ ∃ C : ℝ, ∀ x : AlgPt π,
      |f x - g (x.val (closedPoint (AlgebraicClosure k)))| ≤ C := by
  refine ⟨r.isWeil_of_weil, ?_⟩
  rintro ⟨g, hg, C, hC⟩
  obtain ⟨m, _, _⟩ := r.strict_model π
  exact r.weil_of_isWeil m hg C hC

end AbcDConjecture.Vojta.Comparison
