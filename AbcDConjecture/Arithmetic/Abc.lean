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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.Arithmetic.Nterms
import AbcDConjecture.Arithmetic.Relation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic

/-! # The integer abc inequality -/

public section

open scoped BigOperators
open UniqueFactorizationMonoid

namespace AbcDConjecture

/-- For coprime nonzero integers summing to zero the abc exponent is `1 + ε`, with no
exceptional triples and for every positive `ε` (Conjecture 1). -/
theorem integer_abc (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 0 →
      Finset.univ.gcd ![a, b, c] = 1 →
      (max (max a.natAbs b.natAbs) c.natAbs : ℕ) ≤
        C * ((radical (a * b * c).natAbs : ℕ) : ℝ) ^ (1 + ε) := by
  let δ : ℝ := min ε (1 / 2)
  have hδ : δ ∈ Set.Ioo 0 1 := ⟨lt_min hε (by norm_num), (min_le_right ..).trans_lt (by norm_num)⟩
  obtain ⟨P, C, -, -, hP, bound⟩ := radical_bound_off_exceptionalHypersurface 2 le_rfl δ hδ
  specialize hP rfl
  subst P
  refine ⟨max C 0, ?_⟩
  intro a b c ha hb hc hsum hgcd
  let x : Fin 3 → ℤ := ![a, b, c]
  have hx : IsPrimitiveRelation Finset.univ x := by
    refine ⟨?_, ?_, hgcd⟩
    · intro i _
      fin_cases i <;> assumption
    · rw [Fin.sum_univ_three]
      exact hsum
  have hheight := bound x hx (by simp)
  have hr : (∏ i, (x i).natAbs) = (a * b * c).natAbs := by
    rw [Fin.prod_univ_three, Int.natAbs_mul, Int.natAbs_mul]
    rfl
  rw [hr] at hheight
  let R : ℝ := (radical (a * b * c).natAbs : ℕ)
  have hR : 1 ≤ R := by
    dsimp only [R]
    exact_mod_cast Nat.radical_pos (a * b * c).natAbs
  have hcoord (i : Fin 3) := Finset.le_sup (f := fun j ↦ (x j).natAbs) (Finset.mem_univ i)
  have hmax := max_le (max_le (hcoord 0) (hcoord 1)) (hcoord 2)
  calc
    ((max (max a.natAbs b.natAbs) c.natAbs : ℕ) : ℝ) ≤ (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) :=
      by exact_mod_cast hmax
    _ ≤ C * R ^ (1 + δ) := hheight
    _ ≤ max C 0 * R ^ (1 + δ) := mul_le_mul_of_nonneg_right (le_max_left ..)
      (Real.rpow_nonneg (zero_le_one.trans hR) _)
    _ ≤ max C 0 * R ^ (1 + ε) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR (add_le_add le_rfl (min_le_left ..))) (le_max_right ..)

end AbcDConjecture
