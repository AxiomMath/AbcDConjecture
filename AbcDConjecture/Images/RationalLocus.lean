/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve

/-! # §6 Remark 6.2: the box with finite-rational-point components omitted -/

namespace AbcDConjecture.Images

open Transcendence (qbar)
open Vojta.Unbounded.Four

/-- The rational exceptional set in §6 Remark 6.2 retains all of each box curve
with infinitely many rational chart points, and omits the other box curves. -/
@[expose]
public def rationalBoxLocus (c : ℝ) : Set (Fin 2 → qbar) :=
  ⋃ p ∈ {p ∈ bad c | {x ∈ locus p | ∀ i, coords x i ∈ (⊥ : IntermediateField ℚ qbar)}.Infinite},
    locus p

end AbcDConjecture.Images
