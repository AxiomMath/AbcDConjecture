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
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # The Newton polytope and its lattice widths

Weights for a homogeneous polynomial are taken modulo constant weights. For an
inhomogeneous polynomial only the zero weight is excluded. The minima below use the
natural-number convention `sInf ∅ = 0`; the positive-width statements concern nonempty
families of admissible weights.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.Sparse

variable {ι R : Type*} [CommSemiring R]

/-- View a monomial exponent vector as a point with coordinates in `K`. -/
def exponentPoint (K : Type*) [NatCast K] (e : ι →₀ ℕ) : ι → K :=
  fun i ↦ (e i : K)

/-- The convex hull of the real exponent vectors of the nonzero terms of `f`. -/
def newtonPolytope (f : MvPolynomial ι R) : Set (ι → ℝ) :=
  convexHull ℝ (exponentPoint ℝ '' (f.support : Set (ι →₀ ℕ)))

/-- Affine dimension of the Newton polytope, computed in its space of directions. -/
def newtonDim (f : MvPolynomial ι R) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (newtonPolytope f))

/-- The number of extreme points of the Newton polytope. -/
def cornerCount (f : MvPolynomial ι R) : ℕ :=
  ((newtonPolytope f).extremePoints ℝ).ncard

/-- Maximum minus minimum on a finite set with integer weights. Taking the supremum
of positive parts of pairwise differences gives zero also for an empty set. -/
def weightSpread {α : Type*} (E : Finset α) (s : α → ℤ) : ℕ :=
  E.sup fun e ↦ E.sup fun e' ↦ (s e - s e').toNat

/-- Lattice width in the homogeneous hyperplane: minimize over nonconstant weights. -/
def formWidth (f : MvPolynomial ι R) : ℕ :=
  sInf {z : ℕ | ∃ w : ι → ℤ, (¬ ∃ a : ℤ, ∀ i, w i = a) ∧
    weightSpread f.support (Finsupp.weight w) = z}

/-- Lattice width in the ambient affine space: minimize over nonzero weights. -/
def polyWidth (f : MvPolynomial ι R) : ℕ :=
  sInf {z : ℕ | ∃ w : ι → ℤ, w ≠ 0 ∧ weightSpread f.support (Finsupp.weight w) = z}

end AbcDConjecture.Sparse
