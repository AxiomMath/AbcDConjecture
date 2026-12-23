/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.LinearForms.JointRadical
public import AbcDConjecture.Vojta.Unbounded.Transfer.JacobianInequalities
import AbcDConjecture.Vojta.Unbounded.Switch.BoundedHeightField
import AbcDConjecture.Vojta.Unbounded.Switch.LocalInterpolation
import AbcDConjecture.Vojta.Unbounded.Switch.SeparatedJacobianBound
import AbcDConjecture.Vojta.Unbounded.Switch.SwitchPrinciple
import AbcDConjecture.Vojta.Unbounded.Switch.ElementaryInterpolation
import AbcDConjecture.Vojta.Unbounded.Switch.MonicInterpolation
import AbcDConjecture.Vojta.Unbounded.Switch.GeneratedJacobianBound
import AbcDConjecture.Vojta.Unbounded.Switch.ValuativeDomination
import AbcDConjecture.Vojta.Unbounded.Switch.RationalCharts

/-!
# Rational Jacobian bound from the joint radical estimate

Interpolation for elementary and monic coordinate changes extends the
separated bound to generated charts. Valuative domination then gives the
estimate on arbitrary rational charts.
-/

namespace AbcDConjecture.Vojta.Unbounded
open Switch

private theorem has_interpolation (s : Stage) : s.HasInterpolation := by
  intro ι _ _ x z d n hx hm
  by_cases h : n = 1
  · subst n
    exact interpolation_one hx hm
  · cases hm with
    | monic i p monic deg coeff => exact interpolation_monic i p monic deg coeff
    | _ => exact (h rfl).elim

/-- The joint radical estimate implies the Jacobian bound on rational targets. -/
public theorem rationalJacobianBound_of_jointRadical (hj : LinearForms.JointRadicalBound) :
    RationalJacobianBound :=
  rationalJacobianBound_of_generated valuativeDomination fun s hc =>
    Stage.generatedJacobianBound (separatedJacobianBound hj s hc) (s.canSwitch hc)
      (has_interpolation s)

end AbcDConjecture.Vojta.Unbounded
