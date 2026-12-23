/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Choose.Basic
import AbcDConjecture.Arithmetic.LargeExponents
import AbcDConjecture.Geometry.General

/-! # Finiteness for signed powers of arbitrary length -/

public section

open scoped BigOperators

namespace AbcDConjecture

/-- Above `(n + 1) * n.choose 2` there are finitely many primitive signed-power solutions,
including the exponent, when no proper subsum vanishes (signed-power form of Corollary 1). -/
theorem finite_signedPowers_of_large_exponent (n : ℕ) (hn : 2 ≤ n) :
    {p : (Fin (n + 1) → ℤ) × ℕ | (n + 1) * n.choose 2 < p.2 ∧ (∀ i, p.1 i ≠ 0) ∧
      Finset.univ.gcd (fun i ↦ (p.1 i).natAbs) = 1 ∧ ∃ e : Fin (n + 1) → ℤˣ,
        (∑ i, (e i : ℤ) * p.1 i ^ p.2) = 0 ∧
        NoVanishingSubsum Finset.univ (fun i ↦ (e i : ℤ) * p.1 i ^ p.2)}.Finite := by
  exact Arithmetic.rs_of_integer_bound n hn
    (zeroSum_exceptionalLocus_threshold_and_radical_bound n hn).2.2.2

end AbcDConjecture
