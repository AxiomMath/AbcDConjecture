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
public import Mathlib.Data.Fin.Basic

/-! # Homogeneous coordinates on the hyperplane of zero sums -/

public section

open scoped BigOperators
open MvPolynomial

namespace AbcDConjecture

/-- The `n + 1` coordinate forms on `∑ xᵢ = 0`, after eliminating `x₀`. -/
@[expose] noncomputable def zeroSumCoord (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n + 1) → MvPolynomial (Fin n) R :=
  Fin.cases (-(∑ j : Fin n, X j)) X

/-- The eliminated coordinate is the negative sum of the remaining coordinates. -/
@[simp] theorem zeroSumCoord_zero (R : Type*) [CommRing R] (n : ℕ) :
    zeroSumCoord R n 0 = -(∑ j : Fin n, X j) := by
  unfold zeroSumCoord
  rfl

/-- Each remaining coordinate is the corresponding polynomial variable. -/
@[simp] theorem zeroSumCoord_succ (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    zeroSumCoord R n i.succ = X i := by
  unfold zeroSumCoord
  rfl

end AbcDConjecture
