/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Threshold.V2
import Mathlib.Tactic.NormNum.Basic

/-! # Theorem 4.1: the threshold at level three -/

namespace AbcDConjecture.Threshold

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-- In Theorem 4.1 the two bounds coincide at `n = 3`, independently of the chosen
representative of the reference hyperplane bundle. -/
public theorem threshold_three
    (H : (Proj (homogeneousSubmodule (Fin 3) ℚ)).Modules)
    (hH : Vojta.LineOf (referenceDivisor ℚ 3) H) :
    Vojta.slopeThreshold (projection ℚ 3) (coordinateBoundary ℚ 3) H = 1 / 3 := by
  obtain ⟨hlo, hhi, -⟩ := (zeroSum_threshold_and_all_radical_bounds 3 (by decide)).2.2.2.1 H hH
  apply le_antisymm
  · norm_num at hhi ⊢
    exact hhi
  · norm_num [Nat.choose] at hlo ⊢
    exact hlo

end AbcDConjecture.Threshold
