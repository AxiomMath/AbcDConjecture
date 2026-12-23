/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.Partial
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Rat.Cast.Defs

/-! # Nondegenerate rational power points -/

namespace AbcDConjecture.Sparse

/-- Rational tuples solving the power equation without vanishing nonempty proper partial sums. -/
@[expose] public def rationalPowerPoints {n : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (d : ℕ) : Set (Fin n → ℚ) :=
  {r | MvPolynomial.eval₂ (Int.castRingHom ℚ) (fun i ↦ r i ^ d) f = 0 ∧
    ∀ I, I.Nonempty → I ⊂ f.support →
      MvPolynomial.eval₂ (Int.castRingHom ℚ) (fun i ↦ r i ^ d) (partialForm f I) ≠ 0}

end AbcDConjecture.Sparse
