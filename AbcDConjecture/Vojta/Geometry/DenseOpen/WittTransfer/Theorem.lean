/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.TransferCriterion
import AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.Translation
import AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate
import AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.IndependentReductions
import AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.SymbolExtraction
import AbcDConjecture.Vojta.Geometry.JetCounting.LongJets
import AbcDConjecture.Vojta.Geometry.WittTransition.ImplicitCoordinates
import AbcDConjecture.ABC.Zero.Main

/-!
# Witt transfer in characteristic zero
-/

namespace AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer

/-- Witt transfer supplies cotangent tensors of controlled degree with the prescribed
chartwise denominator budgets. -/
public theorem transferTheorem : TransferTheorem :=
  transfer reductionPrinciple Jets.claim
    (certTheorem Jacobian.Count.long_jets' Jacobian.implicitWittTransition
      AbcDConjecture.ABC.Zero.projection)

end AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer
