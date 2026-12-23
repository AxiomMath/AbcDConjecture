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

/-! # Cancellation equations in the four-term plane chart -/

public section

namespace AbcDConjecture

open MvPolynomial (X)

/-- The three cancellation lines in the chart `[1:x:y:-1-x-y]`. The equation of
`a + d = 0` is normalized to `x + y = 0`. -/
@[expose] def fourTermCancellationLine {R : Type*}
    [CommSemiring R] (p : MvPolynomial (Fin 2) R) : Prop :=
  p = 1 + X 0 ∨ p = 1 + X 1 ∨ p = X 0 + X 1

end AbcDConjecture
