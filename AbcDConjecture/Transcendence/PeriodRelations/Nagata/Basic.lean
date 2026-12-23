/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.SFT
public import AbcDConjecture.Transcendence.PeriodRelations.CompactSupports.Compactification
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Scheme

/-! # Nagata compactifiability over affine bases -/

public section

namespace AbcDConjecture.Transcendence.PeriodRelations

open _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry

/-- Nagata compactification over an affine base. -/
class Nagata : Prop where
  compactifiable {S : Scheme.{0}} [IsAffine S] (X : SFT S) : X.Compactifiable

namespace Nagata

attribute [scoped instance low] compactifiable

end Nagata

end AbcDConjecture.Transcendence.PeriodRelations
