/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Tensor.Dual.SplitPower
public import AbcDConjecture.Transcendence.Shared.ZariskiCurve
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Specialization and elementary size bounds for split powers

In particular for families of pairs polynomial in parameters, vanishing can be checked
on an infinite grid (e.g., roots of unity), and propagated by Zariski closure.
-/

public section
noncomputable section

namespace AbcDConjecture.Transcendence.Tensor.Dual

variable {I : Type*} {n : ℕ}

open Finset

lemma norm_splitPower_le_bits {K : Type*} [NormedField K] {a b : I → K} {B : ℝ}
    (ha : ∀ x, ‖a x‖ ≤ (2 : ℝ) ^ B) (hb : ∀ x, ‖b x‖ ≤ (2 : ℝ) ^ B)
    (j : ℕ) (i : Fin n → I) :
    ‖splitPower n j a b i‖ ≤ (2 : ℝ) ^ ((B + 1) * n) := by
  rw [splitPower_sum_ite, Real.rpow_mul_natCast (by norm_num),
    Real.rpow_add (by norm_num), Real.rpow_one, mul_pow, mul_comm]
  apply (norm_sum_le_of_le _ (n := fun _ ↦ ((2 : ℝ)^B)^n) ?_).trans
  · simpa using mul_le_mul_of_nonneg_right
      (show (n.choose j : ℝ) ≤ 2^n by exact_mod_cast Nat.choose_le_two_pow n j)
      (show 0 ≤ ((2 : ℝ)^B)^n by positivity)
  · intro s _
    rw [norm_prod]
    have h : (∏ _k : Fin n, (2 : ℝ)^B) = ((2 : ℝ)^B)^n := by simp
    rw [← h]
    apply prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    intro k _
    split
    · exact hb _
    · exact ha _

/-! ## Polynomial identities -/

open Polynomial

variable [Finite I]

end AbcDConjecture.Transcendence.Tensor.Dual
