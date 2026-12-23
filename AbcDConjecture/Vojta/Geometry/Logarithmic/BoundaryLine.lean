/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Ideal.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Topology.Sets.Closeds

/-!
# Line of a boundary
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Geometry

open _root_.AlgebraicGeometry (Scheme)
open _root_.AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw)
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData (stalk)
open TopologicalSpace (Closeds)

variable {X : Scheme.{0}}

/-- For an effective Cartier divisor, choose a line with a regular section cutting out the
ideal in every stalk. The choice is arbitrary if no such pair exists. -/
def cartierPair (I : X.IdealSheafData) : Line X × Raw X :=
  Classical.epsilon fun p => p.1.Reg p.2 ∧ ∀ x, stalk I x = Ideal.span {p.2 x}

/-- `O(D)` for an effective Cartier divisor given by its ideal. -/
def cartierLine (I : X.IdealSheafData) : Line X := (cartierPair I).1

/-- The chosen section cutting out the divisor. -/
def cartierSection (I : X.IdealSheafData) : Raw X := (cartierPair I).2

/-- `O(D)` for the reduced closure of `D`, when it is an effective Cartier divisor. -/
def boundaryLine (D : Set X) : Line X :=
  cartierLine (vanishingIdeal (Closeds.closure D))

/-- The chosen section cutting out the reduced closure of the boundary. -/
def boundarySection (D : Set X) : Raw X :=
  cartierSection (vanishingIdeal (Closeds.closure D))

end AbcDConjecture.Vojta.Geometry
