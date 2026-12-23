/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.FourTermImage
import AbcDConjecture.Geometry.FiniteImages

/-! # Integral four-term polynomial images (Corollary 6.1) -/

namespace AbcDConjecture

/-- Corollary 6.1. Above slope `c > 1`, only finitely many geometric image curves come
from integral parametrizations. The marked points are counted after extending coefficients
to `ℚ̄`. -/
public theorem finiteIntegralImages (c : ℝ) (hc : 1 < c) :
    Set.Finite {I : Ideal (MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) |
      ∃ x : Fin 4 → Polynomial ℤ,
        let y := fun i ↦ (x i).map (Int.castRingHom (AlgebraicClosure ℚ))
        IsNonconstantPolynomialRelation y ∧
          c * ((geometricRootCount y : ℝ) - 2) ≤ (maxCoordinateDegree y : ℝ) ∧
          fourTermImageIdeal y = I} := by
  have hfinite : (polynomialImagesAbove c).Finite := finiteImages c hc
  apply hfinite.subset
  rintro I ⟨x, hx⟩
  exact ⟨fun i ↦ (x i).map (Int.castRingHom (AlgebraicClosure ℚ)), hx⟩

end AbcDConjecture
