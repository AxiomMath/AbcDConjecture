/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Comparison.RawSections
public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.KrullDimension

/-!
# Volume criterion for bigness

The section dimension in the volume criterion is `Vojta.dimensionOfSections`, the dimension over
the ground field of global sections of the realized module sheaf.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Filter
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)

namespace AbcDConjecture.Vojta.Geometry

open Bridge (sheaf)

variable {k : Type} [Field k] {X : Scheme.{0}}

/-- The dimension of global sections of the realized framed line over the ground field. -/
def h0 (π : X ⟶ Spec (.of k)) (L : Line X) : ℕ :=
  Vojta.dimensionOfSections π (sheaf L)

/-- Finiteness, effectivity, and maximal growth of global sections of framed lines. -/
structure VolumeFacts (π : X ⟶ Spec (.of k)) (L : Line X) : Prop where
  finite : letI := Comparison.sectionsOver π (sheaf L); Module.Finite k Γ(sheaf L, ⊤)
  eff : Eff L ↔ 0 < h0 π L
  growth : ∃ d : ℕ, (d : WithBot ℕ∞) = topologicalKrullDim X ∧
    (Big L ↔ ∃ C : ℕ, ∃ᶠ n in atTop, n ^ d ≤ C * h0 π (L ^ n)) ∧
    (Big L → ∃ C : ℕ, ∀ᶠ n in atTop, n ^ d ≤ C * h0 π (L ^ n))

/-- The volume criterion over proper integral schemes in characteristic zero. -/
def VolumeSpec : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (.of k)) [IsProper π] (L : Line X), VolumeFacts π L

end AbcDConjecture.Vojta.Geometry
