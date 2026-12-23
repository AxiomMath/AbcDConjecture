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

/-!
# Finite-place costs of a logarithmic coordinate chart
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Geometry.ArithmeticJacobian

open AbcDConjecture.Transcendence.Arith

/-- The step of the logarithmic value group at a finite place; zero at infinity. -/
def step {K : Type} [Field K] [NumberField K] : Place K → ℝ
  | .fin v => Real.log (v.resPrime.val : ℝ) / v.e
  | .inf _ => 0

open scoped Classical in
/-- The cost of a chart charges one step if any coordinate is not a unit. -/
def penalty {K : Type} [Field K] [NumberField K] {I : Type}
    (v : Place K) (f : I → K) : ℝ :=
  if ∀ i, v.abv (f i) = 1 then 0 else step v

end AbcDConjecture.Vojta.Geometry.ArithmeticJacobian
