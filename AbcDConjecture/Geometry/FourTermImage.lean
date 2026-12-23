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
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Nullstellensatz

/-! # The affine images of four-term polynomial identities -/

public section

namespace AbcDConjecture

/-- The ideal of the image in the affine chart of a four-term relation in which its first
coordinate is the denominator and its last is eliminated by the sum relation. -/
@[expose]
noncomputable def fourTermImageIdeal {K : Type*} [Field K] (a : Fin 4 → Polynomial K) :
    Ideal (MvPolynomial (Fin 2) K) :=
  let f := algebraMap (Polynomial K) (RatFunc K)
  MvPolynomial.vanishingIdeal K {fun i : Fin 2 ↦ f (a i.succ.castSucc) / f (a 0)}

/-- Image curves of four-term identities with algebraic coefficients and slope at least `c`,
with the slope condition expressed without division. -/
@[expose]
def polynomialImagesAbove (c : ℝ) : Set (Ideal (MvPolynomial (Fin 2) (AlgebraicClosure ℚ))) :=
  {I | ∃ a : Fin 4 → Polynomial (AlgebraicClosure ℚ), IsNonconstantPolynomialRelation a ∧
    c * ((geometricRootCount a : ℝ) - 2) ≤ (maxCoordinateDegree a : ℝ) ∧ fourTermImageIdeal a = I}

end AbcDConjecture
