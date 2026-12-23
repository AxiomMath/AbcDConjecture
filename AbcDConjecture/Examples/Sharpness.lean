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
public import AbcDConjecture.Examples.Families
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import AbcDConjecture.Examples.BinaryValues
import AbcDConjecture.Examples.Growth
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.NormNum.Basic

/-! # Lower exponents fail for the three families in Remark 6.1 -/

open scoped BigOperators
open UniqueFactorizationMonoid

namespace AbcDConjecture.Examples

/-- For each of the cubic, quintic, and conic families in Remark 6.1, dyadic
specializations violate any bound with an exponent strictly below the degree. -/
public theorem examples_exponents :
    let Obstruction {n : ℕ} (F : ℤ → ℤ → Fin n → ℤ) (d : ℕ) :=
      ∀ e : ℝ, e < (d : ℝ) → ∀ C : ℝ, ∃ k : ℕ, 3 ≤ k ∧
        let x := F (↑((2 ^ k : ℕ) - 1)) 1
        IsPrimitiveRelation Finset.univ x ∧ NoVanishingSubsum Finset.univ x ∧
          C * (↑(radical (∏ i, (x i).natAbs)) : ℝ) ^ e <
            (↑(Finset.univ.sup fun i ↦ (x i).natAbs) : ℝ)
    Obstruction cubicTuple 3 ∧ Obstruction quinticTuple 5 ∧ Obstruction conicTuple 2 := by
  intro Obstruction
  have transfer {n d : ℕ} (F : ℤ → ℤ → Fin n → ℤ) (hd : 0 < d)
      (hF : ∀ k : ℕ, 3 ≤ k → BinaryValueBounds (2 ^ k) d (F (↑((2 ^ k : ℕ) - 1)) 1)) :
      Obstruction F d := by
    intro e he C
    let x (k : ℕ) := F (↑((2 ^ k : ℕ) - 1)) 1
    let H (k : ℕ) : ℝ := ↑(Finset.univ.sup fun i ↦ (x k i).natAbs)
    let R (k : ℕ) : ℝ := ↑(radical (∏ i, (x k i).natAbs))
    have hH (k : ℕ) (hk : 3 ≤ k) : ((2 : ℝ) ^ k) ^ d ≤ H k := by
      dsimp only [H, x]
      exact_mod_cast (hF k hk).2.2.1
    have hR (k : ℕ) (hk : 3 ≤ k) : 1 ≤ R k ∧ R k ≤ 10 * (2 : ℝ) ^ k := by
      dsimp only [R, x]
      constructor
      · exact_mod_cast Nat.radical_pos (∏ i, (x k i).natAbs)
      · exact_mod_cast (hF k hk).2.2.2
    obtain ⟨k, hk, _, hlt⟩ := power_growth_transfer (by norm_num) (by norm_num) hd he C hH hR
    exact ⟨k, hk, (hF k hk).1, (hF k hk).2.1, hlt⟩
  have hcast (k : ℕ) : (↑((2 ^ k : ℕ) - 1) : ℤ) = ↑(2 ^ k : ℕ) - 1 :=
    Int.ofNat_sub (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)))
  refine ⟨transfer cubicTuple (by decide) ?_, transfer quinticTuple (by decide) ?_,
    transfer conicTuple (by decide) ?_⟩
  · intro k hk
    rw [hcast]
    exact (binary_values k hk).1
  · intro k hk
    rw [hcast]
    exact (binary_values k hk).2.1
  · intro k hk
    rw [hcast]
    exact (binary_values k hk).2.2

end AbcDConjecture.Examples
