/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Proj.UnitOpen
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Positivity of framed line bundles

Bigness, effectivity, and effectivity of a positive power for stalkwise-framed line bundles
on schemes in universe zero.
-/

@[expose] public section

open _root_.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw unitOpen)

namespace AbcDConjecture.Vojta.Geometry

variable {X : Scheme.{0}}

/-- A line bundle is big if some positive power has a regular section with nonempty affine
nonvanishing locus. This definition also applies to nonprojective schemes. -/
def Big (L : Line X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ s : Raw X, (L ^ n).Reg s ∧ (∃ x, IsUnit (s x)) ∧
    IsAffineOpen (unitOpen X s)

/-- A line bundle is effective if it has a regular section whose value is a unit somewhere. -/
def Eff (L : Line X) : Prop :=
  ∃ s : Raw X, L.Reg s ∧ ∃ x, IsUnit (s x)

/-- A line bundle is rationally effective if some positive power is effective. -/
def QEff (L : Line X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ Eff (L ^ n)

end AbcDConjecture.Vojta.Geometry
