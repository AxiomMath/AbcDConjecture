/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Coordinate
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Coordinate and subsum loci on the projective hyperplane of zero sums -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped BigOperators

namespace AbcDConjecture

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The reduced support of the union of coordinate hyperplanes after eliminating `x₀`. -/
@[expose] def coordinateBoundary :
    Set (Proj (homogeneousSubmodule (Fin n) R)) :=
  ProjectiveSpectrum.zeroLocus _ {∏ i : Fin (n + 1), zeroSumCoord R n i}

/-- The union of the hyperplanes where a subsum with between two and `n - 1` terms vanishes. -/
@[expose] def subsumLocus :
    Set (Proj (homogeneousSubmodule (Fin n) R)) :=
  {x | ∃ I : Finset (Fin (n + 1)), 2 ≤ I.card ∧ I.card < n ∧
    x ∈ ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) R) {∑ i ∈ I, zeroSumCoord R n i}}

end AbcDConjecture
