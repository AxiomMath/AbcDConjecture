/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs

/-! # Degrees and marked points of polynomial identities -/

public section

open scoped BigOperators

namespace AbcDConjecture

/-- The largest natural degree among a finite family of polynomials. -/
@[expose] def maxCoordinateDegree {ι R : Type*} [Fintype ι] [Semiring R]
    (x : ι → Polynomial R) : ℕ :=
  Finset.univ.sup fun i ↦ (x i).natDegree

/-- For nonzero coordinates over an algebraically closed field, the number of distinct roots
of their product after homogenizing every coordinate to the largest degree. -/
@[expose] noncomputable def geometricRootCount {ι R : Type*} [Fintype ι]
    [CommRing R] [IsDomain R] (x : ι → Polynomial R) : ℕ := by
  classical
  exact (∏ i, x i).roots.toFinset.card +
    if ∃ i, (x i).natDegree < maxCoordinateDegree x then 1 else 0

/-- A zero sum of nonzero polynomials with no common base-ring root, whose entries are not all
scalar multiples of a single polynomial. -/
@[expose] def IsNonconstantPolynomialRelation {ι R : Type*}
    [Fintype ι] [Semiring R] (x : ι → Polynomial R) : Prop :=
  (∀ i, x i ≠ 0) ∧ (∑ i, x i) = 0 ∧
    (∀ a : R, ∃ i, (x i).eval a ≠ 0) ∧
    ¬ ∃ p : Polynomial R, ∀ i, ∃ a : R, x i = Polynomial.C a * p

end AbcDConjecture
