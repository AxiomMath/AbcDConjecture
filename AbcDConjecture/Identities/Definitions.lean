/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Descent.BinaryForms
public import AbcDConjecture.Geometry.Plane.Descent.Pullback
public import AbcDConjecture.Identities.RootCount
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Ideal.Span

/-! # Rational substitutions of polynomial identities (Definition 5.1) -/

public section

namespace AbcDConjecture.Identities

open Polynomial AbcDConjecture.Plane.Descent

variable {K ι : Type*} [Field K] [Fintype ι]

/-- The standing hypotheses of Section 5, before Definition 5.1. The span condition excludes
common factors over `K`, not just common roots belonging to `K`. -/
structure IsIdentity (f : ι → Polynomial K) : Prop where
  ne_zero : ∀ i, f i ≠ 0
  sum_eq_zero : ∑ i, f i = 0
  span_eq_top : Ideal.span (Set.range f) = ⊤
  not_proportional : ¬ ∃ u : Polynomial K, ∀ i, ∃ c : K, f i = C c * u

/-- Substitution by `w = p/q` in Definition 5.1, cleared by `q ^ maxCoordinateDegree G` up to a
single nonzero constant for the entire tuple. The reduced pair with monic denominator fixes only
the scalar ambiguity of the pair, already absorbed by `c`. -/
@[expose]
def IsPullback (f G : ι → Polynomial K) (w : RatFunc K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∀ i, f i = C c * binaryEval (maxCoordinateDegree G) (G i) w.num w.denom

/-- Definition 5.1: the tuple comes from another polynomial identity by a rational
substitution of degree at least two. -/
@[expose]
def IsImprimitive (f : ι → Polynomial K) : Prop :=
  ∃ (G : ι → Polynomial K) (w : RatFunc K), IsIdentity G ∧ 2 ≤ binaryDegree K w ∧ IsPullback f G w

/-- Definition 5.1: no higher-degree rational substitution produces the identity. -/
@[expose]
def IsPrimitive (f : ι → Polynomial K) : Prop := ¬ IsImprimitive f

/-- Homogeneous coordinates of a value on the parameter line, extending the evaluation in
Remark 5.1 to infinity (represented by `none`). -/
@[expose]
noncomputable def parameterValue (f : ι → Polynomial K) (r : Option K) (i : ι) : K :=
  r.elim ((f i).coeff (maxCoordinateDegree f)) (f i).eval

end AbcDConjecture.Identities
