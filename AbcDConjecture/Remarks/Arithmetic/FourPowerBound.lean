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
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import AbcDConjecture.Arithmetic.LargeExponents
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic

/-! # Four signed powers at large exponents

The upper bound in the sharp four-term radical theorem gives joint finiteness of the
integer quadruple and its common exponent when the exponent is at least thirteen.
-/

public section

open scoped BigOperators
open UniqueFactorizationMonoid (radical)

namespace AbcDConjecture.Remarks

/-- Every exponent above three gives a uniform four-term radical bound, and none below
three does. -/
@[expose] def FourTermAbcd : Prop :=
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : Fin 4 → ℤ, IsPrimitiveRelation Finset.univ x →
      NoVanishingSubsum Finset.univ x → (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) ≤
        C * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ (3 + ε)) ∧
    (∀ c : ℝ, c < 3 → ∀ C : ℝ, ∃ x : Fin 4 → ℤ, IsPrimitiveRelation Finset.univ x ∧
      NoVanishingSubsum Finset.univ x ∧ C * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ c <
        (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ))

/-- Primitive nondegenerate solutions of `x^k + y^k ± z^k = w^k` with common exponent
`k ≥ L`, recorded together with `k`. -/
@[expose] def fourTermSignedPowerSolutions (L : ℕ) : Set ((Fin 4 → ℤ) × ℕ) :=
  {p | L ≤ p.2 ∧ (∀ i, p.1 i ≠ 0) ∧
    Finset.univ.gcd (fun i ↦ (p.1 i).natAbs) = 1 ∧ ∃ e : ℤˣ,
      p.1 0 ^ p.2 + p.1 1 ^ p.2 + (e : ℤ) * p.1 2 ^ p.2 = p.1 3 ^ p.2 ∧
      NoVanishingSubsum Finset.univ ![p.1 0 ^ p.2, p.1 1 ^ p.2, (e : ℤ) * p.1 2 ^ p.2,
        -(p.1 3 ^ p.2)]}

/-- The four-term radical theorem implies joint finiteness for `k ≥ 13`, hence also for
`k ≥ 14`. -/
theorem finite_fourPowers_of_fourTermRadicalBound
    (h : FourTermAbcd) :
    (fourTermSignedPowerSolutions 13).Finite ∧ (fourTermSignedPowerSolutions 14).Finite := by
  obtain ⟨C, hC⟩ := h.1 (1 / 8) (by norm_num)
  have hlarge := Arithmetic.finite_signedPowers_of_radical_bound (m := 4) (L := 13)
    (by decide) (by norm_num : (0 : ℝ) ≤ 3 + 1 / 8) (by norm_num) hC
  have h13 : (fourTermSignedPowerSolutions 13).Finite := by
    refine hlarge.subset ?_
    rintro ⟨x, k⟩ ⟨hk, hx, hg, e, heq, hsub⟩
    let signs : Fin 4 → ℤˣ := ![1, 1, e, -1]
    have hu : (fun i ↦ (signs i : ℤ) * x i ^ k) =
        ![x 0 ^ k, x 1 ^ k, (e : ℤ) * x 2 ^ k, -(x 3 ^ k)] := by
      funext i
      fin_cases i <;> simp [signs]
    refine ⟨hk, hx, hg, signs, ?_, hu ▸ hsub⟩
    change (∑ i, (signs i : ℤ) * x i ^ k) = 0
    rw [hu, Fin.sum_univ_four]
    simpa [sub_eq_add_neg] using sub_eq_zero.mpr heq
  refine ⟨h13, h13.subset ?_⟩
  rintro p ⟨hk, hp⟩
  exact ⟨le_trans (by decide : 13 ≤ 14) hk, hp⟩

end AbcDConjecture.Remarks
