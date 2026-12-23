/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Vojta.Comparison.Curves

/-! # Numerical classes of module sheaves

The numerical class of a sheaf is tested after pullback to each integral closed curve.
An isomorphism therefore preserves the whole testing function, not only its value on a
particular presentation of a curve. This also gives transport in both arguments of a slope set.
-/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta.Comparison

variable {X : Scheme.{0}} {L L' H H' : X.Modules}

/-- Isomorphic numerator and denominator sheaves have identical pseudoeffective slope sets. -/
public theorem slopes_congr (e : L ≅ L') (e' : H ≅ H') : slopes L H = slopes L' H' := by
  simp only [slopes, numClass_iso e, numClass_iso e']

end AbcDConjecture.Vojta.Comparison
