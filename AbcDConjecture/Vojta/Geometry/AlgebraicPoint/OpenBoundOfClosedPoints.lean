/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.OpenHeight.ClosedPoints
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Vojta.Comparison.Counting
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Comparison.WeilMachine
import AbcDConjecture.Vojta.Geometry.AlgebraicPoint.MinimalDescent

/-!
# Transfer of the open height inequality to algebraic points

The bounded-degree inequality at closed points applies at the minimal field of definition. On
supports, the reference heights differ from their values over the algebraic closure by a uniformly
bounded amount.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace AbcDConjecture.Vojta.Geometry

attribute [local instance] FieldOfDefinition.num

/-- The closed-point estimate implies the stated estimate for every algebraic point,
for each choice of its field-of-definition datum and its logarithmic Weil height. -/
public theorem openBound_of_closedPoints (bound : ClosedPointOpenHeightBound) :
    Vojta.HeightBoundOnOpen := by
  intro K _ _ X π hp _ hd D hD hproper hpair H hl ha M r hr c hc hct hH hh
  have := (Comparison.projective_iff π).mp hp
  have := AbcDConjecture.AlgebraicGeometry.IsProjective.isProper π
  obtain ⟨A, hA⟩ := Comparison.isLine_iff_exists_representation.mp hl
  obtain ⟨g, hg, B, hB⟩ := hA.isWeil_of_weil hh
  obtain ⟨C, hC⟩ := bound π hp hd D hD hproper hpair H A hA ha g hg M r hr c hc hct
  refine ⟨C + c * B, fun x P hx hdeg => ?_⟩
  have := P.mono_desc
  have hd' := (Comparison.supp_desc x P)
  have h := hC P.desc (by rwa [hd']) hdeg
  rw [hd'] at h
  linarith only [h, mul_le_mul_of_nonneg_left (abs_le.mp (hB x)).2 hc.le]

end AbcDConjecture.Vojta.Geometry
