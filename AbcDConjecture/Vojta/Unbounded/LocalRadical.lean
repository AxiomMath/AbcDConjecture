/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.LocalPenalty

/-!
# The local projective radical
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Unbounded

open AbcDConjecture.Transcendence.Arith AbcDConjecture.Vojta.Geometry.ArithmeticJacobian

open Classical in
/-- The local radical charges one logarithmic step if the coordinates have unequal
absolute values. The step is zero at infinite places. -/
def localRad {ι : Type*} {E : Type} [Field E] [NumberField E] (a : ι → E) (v : Place E) : ℝ :=
  if ∀ i j, v.abv (a i) = v.abv (a j) then 0 else step v

end AbcDConjecture.Vojta.Unbounded
