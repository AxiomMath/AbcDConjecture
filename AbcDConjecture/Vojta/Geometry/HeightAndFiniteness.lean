/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Exceptional.Valid
public import AbcDConjecture.Vojta.Geometry.OpenHeight.ClosedPoints
public import AbcDConjecture.Vojta.Geometry.OpenHeight.ThresholdValidity
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Vojta.Geometry.AlgebraicPoint.OpenBoundOfClosedPoints
import AbcDConjecture.Vojta.Geometry.AlgebraicPoint.TruncatedBoundOfClosedPoints
import AbcDConjecture.Vojta.Geometry.Marking.Finiteness
import AbcDConjecture.Vojta.Geometry.OpenHeight.ResolvedPatches
import AbcDConjecture.Vojta.Geometry.TruncatedBound

/-!
# Height and finiteness theorems for algebraic points

The arithmetic Jacobian theorem gives the truncated bound over the point's minimal field of
definition. The exceptional-locus theorem is supplied by uniform positivity on a dense open
and canonical comparison on log resolutions.
-/

namespace AbcDConjecture.Vojta.Geometry

/-- The truncated height inequality for any positive real error and any bounded relative
field degree, in terms of the original chosen Weil heights. -/
public theorem truncatedInequality : Vojta.TruncatedHeightInequality :=
  truncatedBound_of_closedPoints closedPointTruncatedBound

/-- The open height inequality for points valued in their own residue fields. -/
public theorem closedPointOpenHeightBound : ClosedPointOpenHeightBound :=
  OpenHeight.closedPointOpenHeightBound_of_truncatedBound closedPointTruncatedBound

/-- Every positive real slope below the geometric threshold gives the bounded-degree height
inequality off the geometric exceptional locus, for any chosen Weil height. -/
public theorem openHeightBound : Vojta.HeightBoundOnOpen :=
  openBound_of_closedPoints closedPointOpenHeightBound

/-- Finiteness of rational points and integral sections over finitely generated extensions
on the geometric open, for every arithmetic model in the statement. -/
public theorem integralFiniteness : Vojta.StrongBombieriLang :=
  integralFiniteness_of_heightBound closedPointOpenHeightBound

end AbcDConjecture.Vojta.Geometry
