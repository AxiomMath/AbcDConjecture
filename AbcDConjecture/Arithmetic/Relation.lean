/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Primitive relations and vanishing subsums

A primitive relation is a zero sum of nonzero entries with normalized gcd one.
The subsum condition requires only addition.
-/

public section

open scoped BigOperators

namespace AbcDConjecture

/-- A family of nonzero entries summing to zero with normalized gcd one on `J`. -/
@[expose] def IsPrimitiveRelation {ι R : Type*} [CommSemiring R]
    [NormalizedGCDMonoid R] (J : Finset ι) (x : ι → R) : Prop :=
  (∀ i ∈ J, x i ≠ 0) ∧ (∑ i ∈ J, x i) = 0 ∧ J.gcd x = 1

/-- No nonempty proper subset of the indices gives a zero sum. -/
@[expose] def NoVanishingSubsum {ι M : Type*} [AddCommMonoid M]
    (J : Finset ι) (x : ι → M) : Prop :=
  ∀ I : Finset ι, I.Nonempty → I ⊂ J → ∑ i ∈ I, x i ≠ 0

end AbcDConjecture
