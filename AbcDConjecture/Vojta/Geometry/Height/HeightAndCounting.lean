/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Height.ModelHeight
public import AbcDConjecture.Vojta.Geometry.Height.WeilHeight
import AbcDConjecture.Vojta.Geometry.Height.Archimedean
import AbcDConjecture.Vojta.Geometry.Height.Center
import AbcDConjecture.Vojta.Geometry.Height.Formula
import AbcDConjecture.Vojta.Geometry.Height.Metric
import AbcDConjecture.Vojta.Geometry.Height.Model

/-!
# Existence and comparison of absolute Weil heights

A framed line extends to a proper integral model over the integers, and admits a continuous
Hermitian metric at infinity. Their local prices give a height on scheme points. The choice
of model and metric affects its values at number-field points only by a uniform constant.
-/

public section

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry (Sp)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line pt)

namespace AbcDConjecture.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}

/-- Every line on a proper integral scheme over a number field has an absolute logarithmic
Weil height on its underlying scheme points. -/
theorem exists_isWeil (π : X ⟶ Sp K) [IsProper π] [IsIntegral X] (L : Line X) :
    ∃ h : X → ℝ, IsWeil L h := by
  obtain ⟨m, _, _⟩ := LineModel.exists_strict π L
  obtain ⟨H⟩ := HermitianMetric.exists_metric π L
  obtain ⟨h, hh, _⟩ := m.exactHeight centerSpec H
  exact ⟨h, hh⟩

end AbcDConjecture.Vojta.Geometry
