/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Preorder.Finsupp

/-!
# Line divisor and marked places

A tuple of nonzero functions on a curve determines a divisor in the pullback of the
hyperplane class and a set of marked places above the coordinate hyperplanes.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four

variable (k : Type*) {F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- For a tuple of nonzero functions, the divisor with coefficient `- min_i ord_P (x i)`
at each place `P`. Its class is the pullback of the hyperplane class. -/
def lineDiv [Finite ι] [Nonempty ι] (x : ι → F) : Divisor k F :=
  letI := Fintype.ofFinite ι
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ -divs (x i)

/-- The places where not all coordinate functions have the same order. For nonzero functions,
these are the places mapping into one or more coordinate hyperplanes. -/
def marks (x : ι → F) : Set (Place k F) :=
  {P | ∃ i j, P.ord (x i) ≠ P.ord (x j)}

end AbcDConjecture.Vojta.Unbounded.Four
