/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Extended.Local.Definitions
public import Mathlib.Data.Nat.PrimeFin
import AbcDConjecture.Extended.Local.FiveWeights

/-! # Section 9: the Wooley–Granville conjecture -/

public section

namespace AbcDConjecture.Extended

/-- The Wooley–Granville conjecture of Section 9 at a fixed level `n`: for a primitive relation
`a_0 + ⋯ + a_n = 0` with no vanishing proper subsum,
`max |a_i| ≪_{n,ε} ∏_{p ∣ a_0 ⋯ a_n} p ^ (β_p + ε)`, where `β_p` is `wooleyExponent`. -/
@[expose] def WooleyGranvilleLevel (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : Fin (n + 1) → ℤ,
    IsPrimitiveRelation Finset.univ x → NoVanishingSubsum Finset.univ x →
    ((Finset.univ.sup (fun i ↦ (x i).natAbs) : ℕ) : ℝ) ≤
      C * ∏ p ∈ (∏ i, (x i).natAbs).primeFactors, (p : ℝ) ^ ((wooleyExponent x p : ℝ) + ε)

/-- The Wooley–Granville conjecture of Section 9: the estimate holds at every level `n ≥ 2`. -/
@[expose] def WooleyGranvilleConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → WooleyGranvilleLevel n

/-- The five-term case of the Wooley–Granville conjecture of Section 9, from Theorem 7.1. -/
theorem wooleyGranvilleLevel_four : WooleyGranvilleLevel 4 := by
  intro ε hε
  obtain ⟨C, hC⟩ := five_weights.2 ε hε
  exact ⟨C, fun x hx hsub ↦ (hC x hx hsub).1⟩

end AbcDConjecture.Extended
