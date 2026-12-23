/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fin.VecNotation

/-! # Binary forms for the exceptional families in Remark 6.1 -/

@[expose] public section

namespace AbcDConjecture.Examples

variable {R : Type*} [CommRing R]

/-- The four cubic coordinates in the order of Remark 6.1. -/
def cubicTuple (a b : R) : Fin 4 → R :=
  ![a ^ 3, b ^ 3, 3 * a * b * (a + b), -(a + b) ^ 3]

/-- The five coordinates of the homogeneous quintic identity. -/
def quinticTuple (a b : R) : Fin 5 → R :=
  ![a ^ 5, b ^ 5, 5 * a * b * (a + b) ^ 3, -(5 * a ^ 2 * b ^ 2 * (a + b)), -(a + b) ^ 5]

/-- The quadratic coordinates of Vojta's plane conic. -/
def conicTuple (a b : R) : Fin 4 → R :=
  ![a ^ 2, 2 * a * b, b ^ 2, -(a + b) ^ 2]

end AbcDConjecture.Examples
