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
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Valuation weights for Conjecture 3 and Theorems 2 and 7.1 -/

@[expose] public noncomputable section

namespace AbcDConjecture.Extended

/-- The Conjecture 3 weight: in increasing order, sum the least of
`d_j - d_i + (i-1)` for `1 ≤ i ≤ j`, over `1 ≤ j ≤ n`. -/
def weight {n : ℕ} (d : Fin (n + 1) → ℤ) : ℕ :=
  let s := d ∘ Tuple.sort d
  ∑ j : Fin n, Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (j.val + 1) ↦
    (s j.succ - s ⟨i.val + 1, by omega⟩).toNat + i.val)

/-- The prime weight in Conjecture 3, evaluated at the orders of the absolute coordinates. -/
def primeWeight {n : ℕ} (x : Fin (n + 1) → ℤ)
    (p : ℕ) : ℕ :=
  weight (fun i ↦ (((x i).natAbs.factorization p : ℕ) : ℤ))

/-- The weighted radical, with floor zero for Conjecture 3 or three for Theorem 7.1. -/
def weightedRadical {n : ℕ} (floor : ℕ)
    (x : Fin (n + 1) → ℤ) : ℕ :=
  ∏ p ∈ (∏ i, (x i).natAbs).primeFactors, p ^ max floor (primeWeight x p)

/-- Conjecture 3 at a fixed level; the height constant precedes the integer tuple. -/
def Level (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : Fin (n + 1) → ℤ,
    IsPrimitiveRelation Finset.univ x → NoVanishingSubsum Finset.univ x →
    ((Finset.univ.sup (fun i ↦ (x i).natAbs) : ℕ) : ℝ) ≤ C * (weightedRadical 0 x : ℝ) ^ (1 + ε)

end AbcDConjecture.Extended
