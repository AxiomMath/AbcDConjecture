/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.HeightCriterion
public import AbcDConjecture.Vojta.Geometry.Jacobian.IntegerCriterion
import AbcDConjecture.Vojta.Geometry.Boundary.TruncatedCosts
import AbcDConjecture.Vojta.Geometry.ArithmeticLimit.Jacobian
import AbcDConjecture.Vojta.Geometry.Slope.TangentTensorBound
import AbcDConjecture.Vojta.Geometry.InvariantTheory.TensorCertificate
import AbcDConjecture.Vojta.Geometry.LogDifferential.Isometry
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.BoundedDegree

/-!
# From the integral-chart Jacobian bound to the bounded-degree estimate
-/

namespace AbcDConjecture.Vojta.Geometry.ArithmeticJacobian

/-- An integral-chart bound gives the number-field estimate, via the rational boundary estimate
and the tangent tensor inequality on the limiting globally valued field. -/
public theorem boundedDegree_of_integerJacobian (h : Jacobian.IntegerJacobianBound) :
    BoundedDegreeJacobianBound :=
  boundedDegreeJacobianBound dlogIsometry (arithLimitTheorem (Boundary.rational h))
    (tensorBound InvariantTheory.tensorPrinciple dlogIsometry)

end AbcDConjecture.Vojta.Geometry.ArithmeticJacobian
