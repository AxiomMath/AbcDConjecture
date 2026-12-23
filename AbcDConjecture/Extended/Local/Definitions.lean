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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Radical.NatInt

/-! # Theorem 1 and Section 9: the ordinary level and the exponents of Wooley -/

@[expose] public section

namespace AbcDConjecture.Extended

/-- The uniform estimate in Theorem 1, as a proposition at a fixed level. -/
def PlainLevel (n : ℕ) : Prop :=
  ∀ ε : ℝ, ε ∈ Set.Ioo 0 1 → ∃ C : ℝ, ∀ x : Fin (n + 1) → ℤ,
    IsPrimitiveRelation Finset.univ x → NoVanishingSubsum Finset.univ x →
    ((Finset.univ.sup (fun i ↦ (x i).natAbs) : ℕ) : ℝ) ≤
      C * ((UniqueFactorizationMonoid.radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^
        ((n.choose 2 : ℝ) + ε)

/-- The count `α_p` in Section 9; units are counted with their coordinate indices. -/
def unitCount {ι : Type*} [Fintype ι] (x : ι → ℤ)
    (p : ℕ) : ℕ :=
  (Finset.univ.filter (fun i ↦ ¬ p ∣ (x i).natAbs)).card

/-- The W94 exponent `β_p` at level `n`, in the binomial form of Section 9. -/
def wooleyExponent {n : ℕ} (x : Fin (n + 1) → ℤ)
    (p : ℕ) : ℕ :=
  n.choose 2 - (unitCount x p - 1).choose 2

end AbcDConjecture.Extended
