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
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Image curves of eighth-power identities -/

namespace AbcDConjecture

/-- Image curves of the proposed eighth-power identities over the algebraic numbers. -/
@[expose]
public def eighthPowerIdentityImages : Set (Ideal (MvPolynomial (Fin 2) (AlgebraicClosure ℚ))) :=
  {I | ∃ (r x : Fin 4 → Polynomial (AlgebraicClosure ℚ)) (δ : ℕ), 0 < δ ∧
    (∀ i, (r i).natDegree = 1) ∧ (∀ i, (x i).natDegree = δ) ∧
    Squarefree (∏ i, (r i * x i)) ∧ (∑ i, (r i) ^ 2 * (x i) ^ 8) = 0 ∧
    fourTermImageIdeal (fun i ↦ (r i) ^ 2 * (x i) ^ 8) = I}

end AbcDConjecture
