/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Scale
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import AbcDConjecture.ABC.ScaleBounds
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic

/-!
# Log bounds for scale parameters
-/

namespace AbcDConjecture.ABC.Scale

open Real (exp log)

private lemma log_ceil_exp_le {x : ℝ} (hx : 0 ≤ x) : log ⌈exp x⌉₊ ≤ 1 + x := by
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (Real.exp_pos x))), Real.exp_add]
  calc
    (⌈exp x⌉₊ : ℝ) ≤ 2 * exp x :=
      Nat.ceil_le_two_mul ((by norm_num : (2 : ℝ)⁻¹ ≤ 1).trans (Real.one_le_exp hx))
    _ ≤ exp 1 * exp x :=
      mul_le_mul_of_nonneg_right (le_trans (by norm_num) (Real.add_one_le_exp 1))
        (Real.exp_pos x).le

public section

variable (σ : Scale)

theorem one_le_S : 1 ≤ σ.S := σ.S_gt_one.le

theorem one_le_nB : 1 ≤ σ.n * σ.B :=
  one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr σ.hn) (one_le_pow₀ σ.one_le_S)

theorem mstar_le : σ.mstar ≤ 2 * exp (100 * σ.n * σ.B) :=
  Nat.ceil_le_two_mul ((by norm_num : (2 : ℝ)⁻¹ ≤ 1).trans (Real.one_le_exp
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) σ.B_pos.le)))

theorem le_log_mstar : 100 * σ.n * σ.B ≤ log σ.mstar :=
  (Real.le_log_iff_exp_le (Nat.cast_pos.mpr σ.mstar_pos)).mpr (Nat.le_ceil _)

theorem log_mstar_le : log σ.mstar ≤ 101 * σ.n * σ.B := by
  refine (log_ceil_exp_le (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    σ.B_pos.le)).trans ?_
  linarith only [σ.one_le_nB]

theorem log_N_le : log σ.N ≤ 1001 * σ.n * σ.B := by
  refine (log_ceil_exp_le (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    σ.B_pos.le)).trans ?_
  linarith only [σ.one_le_nB]

end

end AbcDConjecture.ABC.Scale
