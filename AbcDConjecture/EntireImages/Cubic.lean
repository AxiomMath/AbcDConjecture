/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-! # The complex points of a short Weierstrass cubic -/

@[expose] public section

namespace AbcDConjecture.EntireImages

/-- The affine solutions of the short equation, together with its unique point at infinity. -/
def shortCubic (a b : ℂ) : Set (Projectivization ℂ (Fin 3 → ℂ)) :=
  insert (Projectivization.mk ℂ ![0, 1, 0] (by simp))
    {p | ∃ x y : ℂ, y ^ 2 = 4 * x ^ 3 - a * x - b ∧
      p = Projectivization.mk ℂ ![x, y, 1] (by simp)}

end AbcDConjecture.EntireImages
