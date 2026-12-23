/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Height.ClosedPointBound
import AbcDConjecture.Vojta.Geometry.Jacobian.IntegerBound
import AbcDConjecture.Vojta.Geometry.RationalReduction

/-!
# The truncated height bound for closed points

The integer-coordinate Jacobian estimate at the reductions of closed points.
-/

namespace AbcDConjecture.Vojta.Geometry

/-- The truncated height inequality on smooth proper integral schemes over number fields,
for closed points of bounded relative degree. -/
public theorem closedPointTruncatedBound : ClosedPointTruncatedBound :=
  closedPointBound_of_integerJacobian Jacobian.integerJacobianBound

end AbcDConjecture.Vojta.Geometry
