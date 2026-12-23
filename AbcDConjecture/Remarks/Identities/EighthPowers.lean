/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Remarks.Identities.Finite
public import Mathlib.Basic.Complex.Basic
import AbcDConjecture.Remarks.Identities.Real
import AbcDConjecture.Remarks.Identities.Support
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Four-term identities with linear square factors and eighth powers -/

namespace AbcDConjecture

/-- The proposed identity in Remark 6.3 is impossible over the reals. Over the complex
numbers it has the indicated height and marked count and satisfies the slope bound, including
equality in degree one. Over the algebraic numbers finiteness above slope `5/3` entails
finiteness of its images, and an infinite set of images would contradict the four-term
exception theorem. -/
public theorem eighthPowerIdentities :
    (∀ (r x : Fin 4 → Polynomial ℝ) (δ : ℕ), 0 < δ → (∀ i, (r i).natDegree = 1) →
      (∀ i, (x i).natDegree = δ) → ∑ i, r i ^ 2 * x i ^ 8 ≠ 0) ∧
    (∀ (r x : Fin 4 → Polynomial ℂ) (δ : ℕ), 0 < δ → (∀ i, (r i).natDegree = 1) →
      (∀ i, (x i).natDegree = δ) → Squarefree (∏ i, r i * x i) →
      let y := fun i ↦ r i ^ 2 * x i ^ 8
      (∑ i, y i) = 0 → IsNonconstantPolynomialRelation y ∧
        maxCoordinateDegree y = 8 * δ + 2 ∧ geometricRootCount y = 4 * δ + 4 ∧
        (5 / 3 : ℝ) * ((geometricRootCount y : ℝ) - 2) ≤ (maxCoordinateDegree y : ℝ) ∧
        ((5 / 3 : ℝ) * ((geometricRootCount y : ℝ) - 2) = (maxCoordinateDegree y : ℝ) ↔ δ = 1)) ∧
    ((∀ c : ℝ, 1 < c → (polynomialImagesAbove c).Finite) → eighthPowerIdentityImages.Finite) ∧
    (eighthPowerIdentityImages.Infinite → ¬ Vojta.Unbounded.MinimalFourTermException) := by
  refine ⟨fun r x _ ↦ sum_sq_mul_pow_eight_ne_zero r x, ?_,
    finite_eighthPowerIdentityImages_of_finiteImages,
    fun h ↦ (not_minimalFourTermException_of_infinite_eighthPowerIdentityImages h).2⟩
  intro r x δ hδ hr hx hsf y hsum
  obtain ⟨hdeg, hmarks, -, -, hbound, heq⟩ := sq_mul_pow_eight_numerics r x hδ hr hx hsf
  exact ⟨sq_mul_pow_eight_relation r x hδ hr hx hsf hsum, hdeg, hmarks, hbound, heq⟩

end AbcDConjecture
