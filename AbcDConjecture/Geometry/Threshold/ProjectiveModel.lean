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
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # The projective model of the zero-sum hyperplane -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The structure map of projective space in `n` homogeneous variables. -/
def projection (R : Type) [CommRing R] (n : ℕ) :
    Proj (homogeneousSubmodule (Fin n) R) ⟶ Spec (.of R) :=
  let A := homogeneousSubmodule (Fin n) R
  Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap R (A 0)))

/-- The reduced ideal of the hyperplane where the eliminated coordinate is zero. -/
def referenceDivisor (R : Type) [CommRing R] (n : ℕ) :
    (Proj (homogeneousSubmodule (Fin n) R)).IdealSheafData :=
  .vanishingIdeal ⟨ProjectiveSpectrum.zeroLocus _ {zeroSumCoord R n 0},
    ProjectiveSpectrum.isClosed_zeroLocus ..⟩

end AbcDConjecture.Threshold
