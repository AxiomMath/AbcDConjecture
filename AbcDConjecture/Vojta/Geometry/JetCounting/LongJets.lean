/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.JetCounting.TypicalMonomials
public import AbcDConjecture.Vojta.Geometry.JetCounting.UniformConcentration
import AbcDConjecture.Vojta.Geometry.JetCounting.DimensionEstimate
import AbcDConjecture.Vojta.Geometry.JetCounting.SimplexConcentration

/-!
# Simultaneous small images for long jets

Concentration on weighted energy simplices gives simultaneous typical
preimages and a nonzero common image with bounded coefficient cost.
-/

namespace AbcDConjecture.Vojta.Geometry.Jacobian.Count

/-- The common image can use fewer coefficient generators when their cost spaces have
comparable dimensions. -/
public theorem long_jets' : LongJets' := of_concentration concentration

/-- Simultaneous typical preimages at large jet length and scale. -/
public theorem long_jets : LongJets := long_jets'.weaken

end AbcDConjecture.Vojta.Geometry.Jacobian.Count
