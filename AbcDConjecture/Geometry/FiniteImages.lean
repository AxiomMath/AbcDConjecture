/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Identities.RootCount
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Nullstellensatz
import AbcDConjecture.Geometry.ImagesOfFiniteBox
import AbcDConjecture.Vojta.Unbounded.Four.MinimalException

/-! # Finiteness of the image curves of four-term polynomial identities -/

public section

namespace AbcDConjecture

open AbcDConjecture.Vojta.Unbounded (minimal_four_term_exception)

/-- Algebraic-coefficient extension of Corollary 6.1 via §10 Input D(i).
Above any slope `c > 1`, only finitely many image curves arise from four-term polynomial identities
over the algebraic numbers.
-/
theorem finiteImages (c : ℝ) (hc : 1 < c) :
    Set.Finite {I : Ideal (MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) |
      ∃ x : Fin 4 → Polynomial (AlgebraicClosure ℚ),
        IsNonconstantPolynomialRelation x ∧
          c * ((geometricRootCount x : ℝ) - 2) ≤ (maxCoordinateDegree x : ℝ) ∧
          let f := algebraMap (Polynomial (AlgebraicClosure ℚ)) (RatFunc (AlgebraicClosure ℚ))
          MvPolynomial.vanishingIdeal (AlgebraicClosure ℚ)
            {fun i : Fin 2 ↦ f (x i.succ.castSucc) / f (x 0)} = I} :=
  finiteImages_of_inputD c hc minimal_four_term_exception.1

end AbcDConjecture
