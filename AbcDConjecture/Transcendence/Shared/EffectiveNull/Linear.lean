/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Shared.LinearNormalization
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Linear Noether normalization and the Perron relation
-/

@[expose] public section

namespace AbcDConjecture.Transcendence.EffectiveNull

/-!
## Number of variables in an integral polynomial normalization

In a polynomial ring over a field, an injective integral normalization has
as many coordinates as the ambient polynomial ring has variables.
-/

namespace LinearNormalization

export Shared.LinearNormalization (line natDegree_line_le coeff_line_totalDegree
  isIntegral_of_line_root integral_over_new_generators topComponent_ne_zero)

end LinearNormalization

/-!
## Choosing a direction for linear Noether normalization

Over an infinite field the highest homogeneous part of a nonzero polynomial
has a nonzero value on some vector whose first coordinate is nonzero.
-/

namespace LinearNormalization

open MvPolynomial

/-- Choose a direction avoiding both the coordinate hyperplane and the zero set
of the highest homogeneous part. -/
theorem exists_direction {K : Type*} [Field K] [Infinite K] {n : ℕ}
    {p : MvPolynomial (Fin (n + 1)) K} (hp : p ≠ 0) :
    ∃ v : Fin (n + 1) → K, v 0 ≠ 0 ∧ eval v (homogeneousComponent p.totalDegree p) ≠ 0 := by
  classical
  by_contra! h
  apply mul_ne_zero (X_ne_zero (R := K) (0 : Fin (n + 1))) (topComponent_ne_zero hp)
  apply MvPolynomial.funext
  intro v
  by_cases hv : v 0 = 0
  · simp [hv]
  · simp [h v hv]

end LinearNormalization

/-!
## A linear shear eliminating one generator

Given a relation on generators `g₀,…,gₙ`, choose a direction where the
highest homogeneous component of the relation is nonzero. Its restriction to
a line through the sheared generators gives an integral equation. Each original
generator is then integral over the algebra of the `n` sheared generators.
-/

/-!
## Noether normalization by linear combinations of specified generators

Over an infinite field, a dependent tuple admits a linear shear after
which one generator can be removed while preserving integrality. Repeating
this reduction gives an independent tuple in the linear span of the
original one. In a polynomial algebra the length of the tuple is its
number of variables.
-/

/-!
## Counting monomials of bounded total degree for Perron's theorem

Bound the exponent of the first input variable by `B` and the sum of the
remaining `m` exponents by `B`. Substituting polynomials of degree at most
`D` gives output monomials of total degree at most `2 * B * D`.
Dividing each output exponent by `2 * (D + 1)` places the quotients in the
simplex of degree `B`. The remainders account for at most `B` possibilities
when `B = (2 * (D + 1)) ^ m`.
-/

/-!
## Perron's quantitative algebraic-dependence argument

Substitute the given polynomials into a finite family of distinct monomials.
If the coefficient vectors of the images have fewer coordinates than the family
has elements, their linear dependence gives a nonzero polynomial relation.
-/

end AbcDConjecture.Transcendence.EffectiveNull
