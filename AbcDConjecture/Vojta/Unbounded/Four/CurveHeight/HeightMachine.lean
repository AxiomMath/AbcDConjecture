/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.HeightProperties
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.Basic
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.Evaluation
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.Positivity
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.Radical

/-!
# The curve height machine

The divisor height satisfies the height, radical, and field-of-evaluation bounds
on curves over the complex algebraic numbers.
-/

namespace AbcDConjecture.Vojta.Unbounded.Four

open AbcDConjecture.Transcendence (qbar)

/-- The curve height bounds over `qbar` follow from the staged function-field theory. -/
public theorem heightMachine [FunctionFieldTheory.{0, 0} qbar] : HeightMachine where
  divHt_nonneg := CurveHeight.divHt_nonneg
  divHt_lineDiv := CurveHeight.divHt_lineDiv
  divHt_poles := CurveHeight.divHt_poles
  divHt_divs := CurveHeight.divHt_divs
  divHt_equiv := CurveHeight.divHt_equiv
  divHt_lower := CurveHeight.divHt_lower
  rad_compare := CurveHeight.rad_compare
  rad_compare_save := CurveHeight.rad_compare_save
  res_mem := CurveHeight.res_mem

end AbcDConjecture.Vojta.Unbounded.Four
