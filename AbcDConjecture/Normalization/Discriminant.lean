/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! # The logarithm of the relative different norm -/

@[expose] public noncomputable section

open NumberField

namespace AbcDConjecture.Normalization

variable (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

/-- Logarithmic discriminant over `k`, from the different of the rings of integers. -/
def relativeLogDiscriminant : ℝ :=
  Real.log (Ideal.absNorm (differentIdeal (𝓞 k) (𝓞 F))) / Module.finrank k F

/-- Changing the normalization contributes exactly the logarithmic ground-field discriminant. -/
theorem discriminant_tower :
    (Module.finrank ℚ k : ℝ) * Vojta.normalizedLogDiscriminant F =
      relativeLogDiscriminant k F + Real.log |(discr k : ℝ)| := by
  have hTower := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow k (𝓞 k) F (𝓞 F)
  have hDiscr : |(discr F : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 k) (𝓞 F)) : ℝ) * |(discr k : ℝ)| ^ Module.finrank k F := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs] using
      congrArg (fun n : ℕ => (n : ℝ)) hTower
  have hF : |(discr F : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero F)
  have hk : |(discr k : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero k)
  have hNorm : (Ideal.absNorm (differentIdeal (𝓞 k) (𝓞 F)) : ℝ) ≠ 0 := by
    intro h
    exact hF (by simpa only [h, zero_mul] using hDiscr)
  have hkDegree : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hRelDegree : (Module.finrank k F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [Vojta.normalizedLogDiscriminant_eq_log_abs_discr_div_finrank, relativeLogDiscriminant,
    hDiscr, Real.log_mul hNorm (pow_ne_zero _ hk), Real.log_pow,
    ← Module.finrank_mul_finrank ℚ k F, Nat.cast_mul, ← mul_div_assoc,
    mul_div_mul_left _ _ hkDegree, add_div, mul_div_cancel_left₀ _ hRelDegree]

end AbcDConjecture.Normalization
