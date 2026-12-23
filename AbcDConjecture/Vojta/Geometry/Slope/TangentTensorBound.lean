/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.InvariantTheory.TensorInvariants
public import AbcDConjecture.Vojta.Geometry.LogDifferential.Basic
public import AbcDConjecture.Vojta.Geometry.Slope.TangentTensorCriterion
import AbcDConjecture.Vojta.Geometry.Slope.TangentSlopeBound
import AbcDConjecture.Vojta.Geometry.Slope.TensorReduction
import AbcDConjecture.Vojta.Geometry.Slope.TensorSlopeBound

/-!
# The tangent tensor bound

Combines the multilinear slope inequality with logarithmic differential isometry.
-/

namespace AbcDConjecture.Vojta.Geometry

public theorem tensorBound (git : InvariantTheory.TensorPrinciple) (iso : DlogIsometry) :
    TensorBound :=
  tensorReduction (slopeInequality git) (tangentBound_of_transfer iso)

end AbcDConjecture.Vojta.Geometry
