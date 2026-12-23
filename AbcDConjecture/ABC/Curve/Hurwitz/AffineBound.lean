/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Curve.Hurwitz.Filtration
import AbcDConjecture.ABC.Curve.Hurwitz.DiscriminantDegree
import AbcDConjecture.ABC.Curve.Hurwitz.LocalBound

/-!
# Affine Hurwitz bound
-/

namespace AbcDConjecture.ABC.Curve.Hurwitz

public theorem affine_hurwitz_bound.{u, v} : AffineHurwitzBound.{u, v} :=
  hurwitz_of_fiberDefects Local.fiber_defect_bound

end AbcDConjecture.ABC.Curve.Hurwitz
