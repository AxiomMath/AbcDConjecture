/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Logarithmic.DeterminantLine
public import AbcDConjecture.Vojta.Geometry.Logarithmic.BoundaryLine
public import AbcDConjecture.Transcendence.Geo.Log.LogSch
public import AbcDConjecture.Transcendence.Geo.Log.DiffSh
public import AbcDConjecture.Transcendence.Geo.Log.FormsSh

/-!
# The canonical and log canonical lines

The log canonical line is the determinant of the relative differential module tensored with the
boundary line. The relative logarithmic cotangent module uses the divisorial log structure.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory AbcDConjecture.Transcendence
open AbcDConjecture.AlgebraicGeometry.Scheme (𝒪 Line)

namespace AbcDConjecture.Vojta.Geometry

variable {X S : Scheme.{0}}

/-- Relative Kähler differentials, computed with the units log structure. -/
def cotangent (f : X ⟶ S) : ModSh.{0, 0, 0} (𝒪 X) :=
  (DiffSh.rel (LogSch.unitsMap f).log).omega

/-- The relative canonical bundle, intended for smooth schemes of constant relative dimension. -/
def canonical (f : X ⟶ S) : Line X :=
  (cotangent f).detLine

/-- The line of `K_X + D` for a reduced boundary. -/
def logCanonical (f : X ⟶ S) (D : Set X) : Line X :=
  canonical f * boundaryLine D

/-- Relative logarithmic differentials for the Zariski divisorial log structure. -/
def logCotangent (f : X ⟶ S) (D : Set X) : ModSh.{0, 0, 0} (𝒪 X) :=
  (DiffSh.rel ((LogSch.divisorial X Dᶜ).toUnits f).log).omega

end AbcDConjecture.Vojta.Geometry
