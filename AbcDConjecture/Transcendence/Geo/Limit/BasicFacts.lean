/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Limit.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Approximation of schemes and morphisms -/

@[expose] public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry
namespace AbcDConjecture.Transcendence.Spread
universe u

/-- Package of approximation theorems. -/
class BasicFacts : Prop extends Approximation.{u} where
  iso : Spreads (MorphismProperty.isomorphisms Scheme.{u})
  mono : Spreads (MorphismProperty.monomorphisms Scheme.{u})
  affine : Spreads @IsAffineHom.{u}
  separated : Spreads @IsSeparated.{u}
  openImm : Spreads @IsOpenImmersion.{u}
  closedImm : Spreads @IsClosedImmersion.{u}
  immersion : Spreads @IsImmersion.{u}
  surjective : Spreads @Surjective.{u}
  formallyUnramified : Spreads @FormallyUnramified.{u}
  smooth : Spreads @Smooth.{u}
  etale : Spreads @Etale.{u}

namespace BasicFacts

attribute [instance] iso mono affine separated openImm closedImm immersion surjective
  formallyUnramified smooth etale

instance [BasicFacts.{u}] : Spreads (@IsIso Scheme.{u} _) := iso

instance [BasicFacts.{u}] : Spreads (@Mono Scheme.{u} _) := mono

end BasicFacts

end AbcDConjecture.Transcendence.Spread
