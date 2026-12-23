/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic

/-! # Sums of specified terms of a multivariate polynomial -/

namespace AbcDConjecture.Sparse

/-- The sum of the terms of `f` indexed by `I`, with their original coefficients. -/
@[expose] public noncomputable def partialForm {σ R : Type*}
    [CommSemiring R] (f : MvPolynomial σ R) (I : Finset (σ →₀ ℕ)) : MvPolynomial σ R :=
  ∑ a ∈ I, MvPolynomial.monomial a (f.coeff a)

end AbcDConjecture.Sparse
