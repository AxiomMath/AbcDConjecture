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
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! # The Fermat line of Remark 3 -/

@[expose] public noncomputable section

namespace AbcDConjecture.Sparse

open MvPolynomial

/-- The affine line giving the rational Fermat equation of Remark 3 after power substitution. -/
def fermatLine : MvPolynomial (Fin 2) ℤ := X 0 + X 1 - 1

end AbcDConjecture.Sparse
