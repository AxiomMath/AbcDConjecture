/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.HigherAbc.HeightInequality
import AbcDConjecture.Vojta.Unbounded.HigherAbc.JacobianBound
import AbcDConjecture.Vojta.Unbounded.LinearForms.Bounds
import AbcDConjecture.Vojta.Unbounded.LinearForms.JointRadicalBound
import AbcDConjecture.Vojta.Unbounded.Switch.RationalJacobianBound
import AbcDConjecture.Vojta.Unbounded.Transfer.RelativeBound

/-! # Sharp higher abc in bounded relative degree -/

namespace AbcDConjecture.Vojta.Unbounded

/-- Input B (§10): higher abc with a homogeneous exceptional equation, equal to one
for triples. -/
public theorem sharp_higher_abc : SharpHigherAbc :=
  HigherAbc.of_relativeJacobian <| relativeJacobianBound_of_rationalJacobian <|
    rationalJacobianBound_of_jointRadical (LinearForms.JointRadicalBound.of_forms
      LinearForms.uniformFormsBound)

end AbcDConjecture.Vojta.Unbounded
