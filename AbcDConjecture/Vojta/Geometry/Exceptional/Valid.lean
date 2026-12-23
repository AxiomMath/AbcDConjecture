/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Exceptional.Properties
import AbcDConjecture.Vojta.Geometry.DenseOpen.UniformPositivity
import AbcDConjecture.Vojta.Geometry.Exceptional.Framed.Locus
import AbcDConjecture.Vojta.Geometry.Logarithmic.Discrepancy

/-!
# The exceptional locus theorem

The exceptional locus is independent of the resolution, and one dense open gives a uniform
positivity bound over all source morphisms.
-/

namespace AbcDConjecture.Vojta.Geometry

/-- The geometric exceptional locus of a log-general-type pair is proper and closed, is
compatible with field extension, and admits the uniform bound for all source morphisms. -/
public theorem exceptional_valid : ExceptionalLocusTheorem :=
  exceptionalLocusTheorem canonicalSpec DenseOpen.denseOpen

end AbcDConjecture.Vojta.Geometry
