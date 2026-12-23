/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Jacobian.IntegerCriterion
import AbcDConjecture.ABC.FiniteObstruction
import AbcDConjecture.Vojta.Geometry.JetCounting.LongJets
import AbcDConjecture.Vojta.Geometry.WittTransition.ImplicitCoordinates
import AbcDConjecture.Vojta.Geometry.WittTransition.RationalChart
import AbcDConjecture.Vojta.Geometry.Jacobian.ObstructionBound
import AbcDConjecture.Vojta.Geometry.Jacobian.AmbientBound

/-!
# Jacobian bound on rational targets
-/

namespace AbcDConjecture.Vojta.Geometry.Jacobian

/-- Jacobian bound from Witt jets. -/
public theorem integerJacobianBound : IntegerJacobianBound :=
  have twist : RationalCertificate :=
    rationalCertificate implicitWittTransition Count.long_jets
  Ambient.bound twist (JetObstruction.arithmeticObstruction AbcDConjecture.ABC.finite_obstruction)

end AbcDConjecture.Vojta.Geometry.Jacobian
