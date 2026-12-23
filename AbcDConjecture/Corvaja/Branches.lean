/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Polynomial.Basic

/-! # Branch polynomials of rational and elliptic double covers -/

namespace AbcDConjecture.Corvaja

open Polynomial

/-- With the line parameter squared, both the rational and elliptic charts are double covers. -/
@[expose] public noncomputable def branchPolynomial
    {k : Type*} [CommRing k] (g : ℕ) (a b : k) : k[X] :=
  if g = 0 then X else X ^ 3 + C a * X + C b

end AbcDConjecture.Corvaja
