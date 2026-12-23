/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.DenseOpen.Positivity
import AbcDConjecture.Vojta.Geometry.DenseOpen.GeometricTransfer
import AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.Theorem
import AbcDConjecture.Vojta.Geometry.DenseOpen.ArcCriterion
import AbcDConjecture.Vojta.Geometry.Arc.EffectivityTheorem
import AbcDConjecture.Vojta.Geometry.Arc.DeterminantBound
import AbcDConjecture.Vojta.Geometry.InvariantTheory.TensorCertificate
import AbcDConjecture.Vojta.Geometry.Logarithmic.LocalFormula

/-!
# Uniform positivity on a dense open

The dlog generator, Witt transfer and the arc determinant estimate give a single open set
and a single positive exponent before the source of the pullback is chosen.
-/

namespace AbcDConjecture.Vojta.Geometry.DenseOpen

/-- Uniform positivity of the log canonical power on the admissible pullbacks. -/
public theorem denseOpen : DenseOpenTheorem :=
  denseOpen_step chartGeneratorThm WittTransfer.transferTheorem
    (arc (Arc.arc InvariantTheory.tensorPrinciple Arc.HeightFiltration.cheapDeterminant))

end AbcDConjecture.Vojta.Geometry.DenseOpen
