/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Lang.Induction
import AbcDConjecture.Vojta.Geometry.Scheme.GeometricIntegrality

/-! # Geometric integrality from rational density

Rational density supplies geometric integrality for the pair.
-/

open _root_.AlgebraicGeometry

namespace AbcDConjecture.Vojta.Geometry.Lang

/-- Dense rational points give exactly the geometric integrality required for the variety
supporting the curve family at each induction step. -/
public theorem finiteness_of_numberFields_of_curveSpecialization {k : Type} [Field k] [CharZero k]
    [Algebra.EssFiniteType ℚ k] (nf : NumberFieldFiniteness) (specialize : CurveSpecialization) :
    Finiteness k := by
  refine finiteness_of_numberFields nf ?_ specialize
  intro L _ _ _ X _ q _ h
  exact Geometry.geom_integral_of_dense q h

end AbcDConjecture.Vojta.Geometry.Lang
