/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Hurwitz
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.WeakRiemannRoch
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros

/-! # Function-field theory over an algebraically closed field of characteristic zero

Realize the place and divisor constructions on normalized affine charts, establish weak
Riemann–Roch from the divisor theory, and apply the affine Hurwitz estimate to the pole
filtration. The ground and function fields may lie in distinct universes.
-/

namespace AbcDConjecture.Vojta.Unbounded.Four

/-- Residues, divisor degrees, weak Riemann–Roch, and the fiber and ramification bounds
for all geometric curve fields over `k` of the indicated universe. -/
public theorem functionFieldTheory.{u, v} (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] :
    FunctionFieldTheory.{u, v} k := by
  have : DivisorTheory.{u, v} k := FunctionField.divisorTheory
  have : RiemannRochBounds.{u, v} k := FunctionField.weakRR
  exact FunctionField.finish

end AbcDConjecture.Vojta.Unbounded.Four
