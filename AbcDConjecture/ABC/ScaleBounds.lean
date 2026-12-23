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
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Tactic.NormNum.Pow

/-!
# Basic bounds for scale parameters
-/

public section

namespace AbcDConjecture.ABC.Scale

variable (σ : Scale)

theorem S_gt_one : 1 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
theorem S_pos : 0 < σ.S := zero_lt_one.trans σ.S_gt_one
theorem n_pos : 0 < σ.n := σ.hn

theorem Cstar_pos : 0 < σ.Cstar := pow_pos σ.S_pos _
theorem rho_pos : 0 < σ.rho := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem zeta_pos : 0 < σ.zeta := one_div_pos.mpr σ.S_pos
theorem zeta_le_one : σ.zeta ≤ 1 := (div_le_one σ.S_pos).mpr σ.S_gt_one.le

theorem B_pos : 0 < σ.B := pow_pos σ.S_pos _
theorem mstar_pos : 0 < σ.mstar := Nat.ceil_pos.mpr (Real.exp_pos _)
theorem N_pos : 0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)

theorem gamma_pos : 0 < σ.gamma := σ.rho_pos
theorem a_pos : 0 < σ.a := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem beta_pos : 0 < σ.beta := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem lam_pos : 0 < σ.lam := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem kappa_pos : 0 < σ.kappa := pow_pos σ.S_pos _
theorem cmask_pos : 0 < σ.cmask := pow_pos σ.S_pos _

theorem mstar_gt_one : 1 < σ.mstar := by
  apply Nat.lt_ceil.mpr
  rw [Nat.cast_one, Real.one_lt_exp_iff]
  exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.n_pos)) σ.B_pos

end AbcDConjecture.ABC.Scale
