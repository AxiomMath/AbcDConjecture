/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Lattice
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Defs.Lattice
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! # Ideals generated in a local ring

Combining generators of two proper ideals in a local ring still generates a proper ideal:
both sets of generators lie in the maximal ideal. Use `Ideal.span` directly for ideals generated
by a family or a singleton.
-/

@[expose] public section

namespace AbcDConjecture.Transcendence.Resolution

/-- The sum of two proper ideals of a local ring is proper. -/
lemma sup_proper {R : Type*} [CommRing R] [IsLocalRing R] {I J : Ideal R}
    (hi : I ≠ ⊤) (hj : J ≠ ⊤) : I ⊔ J ≠ ⊤ :=
  ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (sup_le (IsLocalRing.le_maximalIdeal hi) (IsLocalRing.le_maximalIdeal hj))

end AbcDConjecture.Transcendence.Resolution
