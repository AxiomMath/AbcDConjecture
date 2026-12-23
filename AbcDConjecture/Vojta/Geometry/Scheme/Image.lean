/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.Irreducible
import AbcDConjecture.Transcendence.Geo.Point.Density
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Topology.Continuous

/-!
# Scheme-theoretic images

Irreducibility and integrality descend along suitable dominant morphisms. In particular,
the scheme-theoretic image of an integral scheme under a quasi-compact morphism is integral.
A schematically dominant quasi-compact immersion is an open immersion.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta.Geometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The target of a dominant morphism from an irreducible scheme is irreducible. -/
theorem irreducibleSpace_of_isDominant [IrreducibleSpace X] [IsDominant f] :
    IrreducibleSpace Y := by
  rw [irreducibleSpace_def, Set.top_eq_univ, ← f.denseRange.closure_range, ← Set.image_univ]
  exact ((IrreducibleSpace.isIrreducible_univ X).image f f.continuous.continuousOn).closure

/-- Integrality descends along quasi-compact schematically dominant morphisms. -/
theorem isIntegral_of_schemeDominant [IsSchemeTheoreticallyDominant f] [QuasiCompact f]
    [IsIntegral X] : IsIntegral Y := by
  have := _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.isReduced f
  have := irreducibleSpace_of_isDominant f
  exact isIntegral_of_irreducibleSpace_of_isReduced _

open CategoryTheory.Limits in
/-- Over a one-point integral base, geometric integrality descends along quasi-compact
schematically dominant morphisms. -/
theorem geomIntegral_of_schemeDominant {Z : Scheme.{u}} (g : Y ⟶ Z)
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f] [IsIntegral Z] [Subsingleton Z]
    (h : GeometricallyIntegral (f ≫ g)) : GeometricallyIntegral g := by
  constructor
  intro K _ z P fst snd hp
  have : Flat fst := MorphismProperty.of_isPullback hp.flip inferInstance
  have := h.geometrically_isIntegral _ _ _ ((IsPullback.of_hasPullback f fst).paste_vert hp)
  exact isIntegral_of_schemeDominant (pullback.snd f fst)

/-- A quasi-compact morphism from an integral scheme has integral scheme-theoretic image. -/
theorem isIntegral_image [QuasiCompact f] [IsIntegral X] : IsIntegral f.image :=
  isIntegral_of_schemeDominant f.toImage

end AbcDConjecture.Vojta.Geometry
