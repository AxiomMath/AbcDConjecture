/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension

/-! # Assembly statement: finite projective dimension over smooth algebras -/

@[expose] public section

universe u

namespace AbcDConjecture.Transcendence

/-- Finite modules over smooth algebras over fields have finite projective dimension. -/
def SmoothPD : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    (M : ModuleCat.{u} R) [Module.Finite R M],
    ∃ n : ℕ, CategoryTheory.HasProjectiveDimensionLE M n

end AbcDConjecture.Transcendence
