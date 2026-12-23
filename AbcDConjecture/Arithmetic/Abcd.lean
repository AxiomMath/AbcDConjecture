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
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Data.Finset.Lattice.Fold
import AbcDConjecture.Arithmetic.CubicSharpness
import AbcDConjecture.Arithmetic.FourTermChart
import AbcDConjecture.Arithmetic.FourTermWeights
import AbcDConjecture.Geometry.FourTermPlane
import AbcDConjecture.Transcendence.Arith.Galois
import AbcDConjecture.Transcendence.Basic
import AbcDConjecture.Vojta.Unbounded.FieldTerms
import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
import AbcDConjecture.Vojta.Unbounded.Four.MinimalExceptionStatement
import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
import AbcDConjecture.Vojta.Unbounded.Four.MinimalException
import AbcDConjecture.Geometry.CancellationLine
import Mathlib.Tactic.Linarith

/-! # The sharp four-term exponent -/

public section

open scoped BigOperators
open UniqueFactorizationMonoid

namespace AbcDConjecture

open Vojta.Unbounded.Four

private theorem cancellationLine_of_mem_box {s : Curve} {ε : ℝ} (hε : 0 < ε)
    (hs : Box (3 + ε) s) : fourTermCancellationLine s.poly := by
  by_contra hn
  obtain ⟨hr, hlog, hm⟩ := fourTermPlane_logDegree_bounds_and_sharpness.1 s
  have hp : 0 < 2 * (s.g : ℤ) - 2 + s.r := lt_of_not_ge (hn ∘ hlog.mp)
  specialize hm hn
  rcases hs with ⟨hg, he⟩ | ⟨hg, he⟩
  · rw [hg] at hp hm
    have hr' : (2 : ℝ) < s.r := by exact_mod_cast (show 2 < s.r by omega)
    have hm' : (s.m : ℝ) ≤ 3 * ((s.r : ℝ) - 2) := by
      exact_mod_cast (show (s.m : ℤ) ≤ 3 * ((s.r : ℤ) - 2) by omega)
    have := mul_pos hε (sub_pos.mpr hr')
    linarith
  · rw [hg] at hm
    have hr' : (0 : ℝ) < s.r := by exact_mod_cast (show 0 < s.r by omega)
    have hm' : (s.m : ℝ) ≤ 3 * (s.r : ℝ) := by
      exact_mod_cast (show (s.m : ℤ) ≤ 3 * s.r by omega)
    have := mul_pos hε hr'
    linarith

/-- The four-term inequality holds with every exponent above three and none below three
(Theorem 6.1). -/
theorem fourTerm_radical_exponent_sharp :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : Fin 4 → ℤ, IsPrimitiveRelation Finset.univ x →
      NoVanishingSubsum Finset.univ x → (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) ≤
        C * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ (3 + ε)) ∧
    (∀ c : ℝ, c < 3 → ∀ C : ℝ, ∃ x : Fin 4 → ℤ, IsPrimitiveRelation Finset.univ x ∧
      NoVanishingSubsum Finset.univ x ∧ C * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ c <
        (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ)) := by
  refine ⟨?_, abcd_sharpness⟩
  intro ε hε
  let E := (⊥ : IntermediateField ℚ Transcendence.qbar)
  have hD := Vojta.Unbounded.minimal_four_term_exception.1.1 (3 + ε) (by linarith)
  obtain ⟨C, hC⟩ := hD.upper 1 zero_lt_one
  refine ⟨Real.exp (C * Vojta.Unbounded.cost 1 E), ?_⟩
  intro x hx hsub
  obtain ⟨y, hy, hcoords, hlines⟩ := Arithmetic.exists_fourTerm_chart x hx hsub
  have hgood : y ∉ exceptional (3 + ε) := by
    intro h
    rcases Set.mem_iUnion.mp h with ⟨p, hp⟩
    rcases Set.mem_iUnion.mp hp with ⟨⟨s, hs, rfl⟩, hy'⟩
    exact hlines s.poly (cancellationLine_of_mem_box hε hs) hy'
  obtain ⟨hmem, hheight, hrad⟩ := Arithmetic.fourTerm_chart_weights x
    (fun i ↦ hx.1 i (Finset.mem_univ _)) hx.2.2 y hcoords
  have h := hC E y hy hgood hmem
  rw [hheight] at h
  have hle := h.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hrad (show 0 ≤ 3 + ε by linarith)) _)
  have hH : 0 < (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) :=
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hx.1 0 (Finset.mem_univ _)))).trans_le
      (Finset.le_sup (f := fun i ↦ (x i).natAbs) (Finset.mem_univ (0 : Fin 4)))
  have hR : 0 < (radical (∏ i, (x i).natAbs) : ℕ) := Nat.pos_of_ne_zero radical_ne_zero
  have hexp := Real.exp_le_exp.mpr hle
  rw [Real.exp_log (by exact_mod_cast hH), Real.exp_add, mul_comm (3 + ε),
    Real.exp_mul, Real.exp_log (by exact_mod_cast hR)] at hexp
  simpa only [mul_comm _ (Real.exp _)] using hexp

end AbcDConjecture
