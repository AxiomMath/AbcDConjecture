/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Wronskian
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Derivation.Basic

/-! # Wronskian weight under a change of derivation for Proposition 6.1 -/

public section

namespace AbcDConjecture.Extended.Granville

open Vojta.Unbounded.Four.LowGenus
open Finset

section Transport

variable {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
  (D : Derivation k R R) (h : R)

/-- The coefficient in row `r`, column `s` of the change of jet rows from `D` to `h • D`. -/
private def transportCoeff : ℕ → ℕ → R
  | 0, s => if s = 0 then 1 else 0
  | r + 1, 0 => h * D (transportCoeff r 0)
  | r + 1, s + 1 => h * D (transportCoeff r (s + 1)) + h * transportCoeff r s

private theorem transportCoeff_of_lt (r : ℕ) {s : ℕ} (hrs : r < s) :
    transportCoeff D h r s = 0 := by
  induction r generalizing s with
  | zero => simp [transportCoeff, Nat.ne_of_gt hrs]
  | succ r ih =>
    cases s with
    | zero => exact False.elim (Nat.not_lt_zero _ hrs)
    | succ s =>
      simp [transportCoeff, ih (Nat.lt_of_succ_lt_succ hrs),
        ih (Nat.lt_trans (Nat.lt_succ_self r) hrs)]

private theorem transportCoeff_diag (r : ℕ) : transportCoeff D h r r = h ^ r := by
  induction r with
  | zero => simp [transportCoeff]
  | succ r ih =>
    simp [transportCoeff, transportCoeff_of_lt D h r (Nat.lt_succ_self r), ih, pow_succ']

private theorem smul_derivation_pow_apply (z : R) (r : ℕ) :
    ((h • D).toLinearMap ^ r) z =
      ∑ s ∈ range (r + 1), transportCoeff D h r s * (D.toLinearMap ^ s) z := by
  let v (s : ℕ) := (D.toLinearMap ^ s) z
  have hv (s : ℕ) : D (v s) = v (s + 1) := by
    simp only [v, pow_succ', Module.End.mul_apply, Derivation.coeFn_coe]
  change ((h • D).toLinearMap ^ r) z = ∑ s ∈ range (r + 1), transportCoeff D h r s * v s
  induction r with
  | zero => simp [transportCoeff, v]
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, Derivation.coeFn_coe, Derivation.smul_apply,
      smul_eq_mul, ih, map_sum, mul_sum]
    calc
      _ = (∑ s ∈ range (r + 1), h * D (transportCoeff D h r s) * v s) +
            ∑ s ∈ range (r + 1), h * transportCoeff D h r s * v (s + 1) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro s _
        rw [D.leibniz, smul_eq_mul, smul_eq_mul, hv, mul_add]
        ac_rfl
      _ = _ := by
        have htail : (∑ s ∈ range (r + 2), h * D (transportCoeff D h r s) * v s) =
            ∑ s ∈ range (r + 1), h * D (transportCoeff D h r s) * v s := by
          rw [sum_range_succ]
          simp [transportCoeff_of_lt D h r (Nat.lt_succ_self r)]
        rw [← htail, sum_range_succ' _ (r + 1),
          sum_range_succ' (fun s => transportCoeff D h (r + 1) s * v s) (r + 1)]
        simp only [transportCoeff, add_mul, sum_add_distrib]
        ac_rfl

end Transport

/-- Scaling the derivation by `h` multiplies a Wronskian by `h ^ (n.choose 2)`, the factor needed
for Proposition 6.1. -/
theorem wr_smul_derivation {k R : Type*} [Field k]
    [CommRing R] [Algebra k R] (D : Derivation k R R) (h : R) {n : ℕ} (f : Fin n → R) :
    wr (h • D) f = h ^ (n.choose 2) * wr D f := by
  let T : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => transportCoeff D h i.val j.val
  have htri : T.IsLowerTriangular := by
    intro i j hij
    exact transportCoeff_of_lt D h i.val (show i.val < j.val from hij)
  have hdet : T.det = h ^ (n.choose 2) := by
    rw [T.det_of_isLowerTriangular htri]
    simp only [T, Matrix.of_apply, transportCoeff_diag]
    rw [prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id,
      Nat.choose_two_right]
  unfold wr
  rw [← hdet, ← Matrix.det_mul]
  apply congrArg Matrix.det
  ext i j
  simp only [T, Matrix.mul_apply, Matrix.of_apply]
  rw [smul_derivation_pow_apply, Fin.sum_univ_eq_sum_range
    (fun s => transportCoeff D h i.val s * (D.toLinearMap ^ s) (f j))]
  refine sum_subset (range_mono i.isLt) ?_
  intro s _ hs
  rw [mem_range, not_lt] at hs
  rw [transportCoeff_of_lt D h i.val hs, zero_mul]

end AbcDConjecture.Extended.Granville
