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
public import AbcDConjecture.Vojta.Unbounded.Four.MinimalExceptionStatement
import AbcDConjecture.Geometry.ImagesOfFiniteBox
import AbcDConjecture.Remarks.Identities.Support
import Mathlib.Tactic.NormNum

/-! # Finiteness of the curves parametrized by eighth-power identities -/

public section

namespace AbcDConjecture

open Vojta.Unbounded

private theorem eighthPowerIdentityImages_subset :
    eighthPowerIdentityImages ⊆ polynomialImagesAbove (5 / 3) := by
  rintro I ⟨r, x, δ, hδ, hr, hx, hsf, hsum, hI⟩
  obtain ⟨-, -, -, -, hbound, -⟩ := sq_mul_pow_eight_numerics r x hδ hr hx hsf
  exact ⟨_, sq_mul_pow_eight_relation r x hδ hr hx hsf hsum, hbound, hI⟩

/-- Finiteness above slope `5/3` gives finiteness of the images of the eighth-power identities,
including when the factor degree varies. -/
theorem finite_eighthPowerIdentityImages_of_finiteImages
    (hFinite : ∀ c : ℝ, 1 < c → (polynomialImagesAbove c).Finite) :
    eighthPowerIdentityImages.Finite :=
  (hFinite (5 / 3) (by norm_num)).subset eighthPowerIdentityImages_subset

/-- Infinitely many distinct images would violate finiteness of the four-term exceptional box
at `5/3`, and hence contradict the four-term exception theorem. -/
theorem not_minimalFourTermException_of_infinite_eighthPowerIdentityImages
    (hinf : eighthPowerIdentityImages.Infinite) :
    ¬ (Four.bad (5 / 3)).Finite ∧ ¬ MinimalFourTermException := by
  have hc : (1 : ℝ) < 5 / 3 := by norm_num
  have hbad : ¬ (Four.bad (5 / 3)).Finite := fun h ↦
    hinf ((finiteImages_of_finite_bad _ hc h).subset eighthPowerIdentityImages_subset)
  exact ⟨hbad, fun hD ↦ hbad (hD.1 _ hc).finite⟩

end AbcDConjecture
