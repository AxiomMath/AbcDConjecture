/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Remarks.Identities.Images
public import Mathlib.Basic.Complex.Basic
import AbcDConjecture.Geometry.FiniteImages
import AbcDConjecture.Remarks.Identities.EighthPowers

/-! # Real obstruction and algebraic image finiteness (Remark 6.3) -/

namespace AbcDConjecture

/-- The eighth-power identities in Remark 6.3 have no real solutions. Their squarefree
complex solutions satisfy the `5/3` bound, and the algebraic solutions have only finitely
many distinct image curves. -/
public theorem eighthPowerIdentitiesAndFiniteness :
    (∀ (r x : Fin 4 → Polynomial ℝ) (δ : ℕ), 0 < δ → (∀ i, (r i).natDegree = 1) →
      (∀ i, (x i).natDegree = δ) → ∑ i, r i ^ 2 * x i ^ 8 ≠ 0) ∧
    (∀ (r x : Fin 4 → Polynomial ℂ) (δ : ℕ), 0 < δ → (∀ i, (r i).natDegree = 1) →
      (∀ i, (x i).natDegree = δ) → Squarefree (∏ i, r i * x i) →
      let y := fun i ↦ r i ^ 2 * x i ^ 8
      (∑ i, y i) = 0 → IsNonconstantPolynomialRelation y ∧
        maxCoordinateDegree y = 8 * δ + 2 ∧ geometricRootCount y = 4 * δ + 4 ∧
        (5 / 3 : ℝ) * ((geometricRootCount y : ℝ) - 2) ≤ (maxCoordinateDegree y : ℝ) ∧
        ((5 / 3 : ℝ) * ((geometricRootCount y : ℝ) - 2) = (maxCoordinateDegree y : ℝ) ↔ δ = 1)) ∧
    eighthPowerIdentityImages.Finite := by
  obtain ⟨hReal, hComplex, hFinite, -⟩ := eighthPowerIdentities
  exact ⟨hReal, hComplex, hFinite finiteImages⟩

end AbcDConjecture
