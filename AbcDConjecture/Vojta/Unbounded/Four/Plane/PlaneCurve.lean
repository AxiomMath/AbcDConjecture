/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# Four-term plane curves

The affine chart `[1 : x : y : -1 - x - y]` contains the complement of the coordinate
hyperplanes. An irreducible curve meeting this complement is specified by its bivariate
equation, normalized to have lexicographic leading coefficient one.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four

open AbcDConjecture.Transcendence (qbar)

/-- The polynomial ring of the affine chart. -/
abbrev Poly := MvPolynomial (Fin 2) qbar

/-- Homogeneous coordinates in the chart where the first coordinate is one. -/
def coords {R : Type} [CommRing R] (x : Fin 2 → R) : Fin 4 → R :=
  ![1, x 0, x 1, -1 - x 0 - x 1]

/-- The complement of the coordinate hyperplanes in the affine chart. -/
def U (x : Fin 2 → qbar) : Prop :=
  ∀ i, coords x i ≠ 0

/-- The zero locus of a polynomial away from the coordinate hyperplanes. -/
def locus (p : Poly) : Set (Fin 2 → qbar) :=
  {x | U x ∧ MvPolynomial.eval x p = 0}

/-- An irreducible, normalized equation whose locus meets the boundary complement. -/
structure PlaneCurve (p : Poly) : Prop where
  /-- The equation is irreducible. -/
  irr : Irreducible p
  /-- Its lexicographic leading coefficient is one. -/
  monic : MonomialOrder.lex.leadingCoeff p = 1
  /-- The equation has a point outside all coordinate hyperplanes. -/
  meets : (locus p).Nonempty

/-- A plane curve encoded by a normalized equation. -/
@[ext] structure Curve where
  /-- The normalized defining polynomial. -/
  poly : Poly
  /-- The defining polynomial satisfies the plane curve conditions. -/
  valid : PlaneCurve poly

/-- The plane degree of a curve. -/
def Curve.m (s : Curve) : ℕ := s.poly.totalDegree

end AbcDConjecture.Vojta.Unbounded.Four
