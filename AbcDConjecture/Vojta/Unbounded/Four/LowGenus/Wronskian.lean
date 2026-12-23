/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Derivation.Basic
import AbcDConjecture.RingTheory.Derivation.Iterate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Homogeneity of a differential Wronskian

Multiplying every function by the same factor multiplies the Wronskian by a power of
that factor. The iterated product rule gives a lower triangular change of rows.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.LowGenus

open AbcDConjecture.RingTheory.Derivation

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
  (δ : Derivation k R R) {m : ℕ}

/-- The Wronskian determinant, with the original functions in the first row. -/
def wr (f : Fin m → R) : R :=
  (Matrix.of fun i j : Fin m => (δ.toLinearMap ^ i.val) (f j)).det

open Finset in
/-- Scaling every function by `u` scales their Wronskian by `u ^ m`. -/
theorem wr_scale (f : Fin m → R) (u : R) :
    wr δ (fun j => u * f j) = u ^ m * wr δ f := by
  let T := Matrix.of fun i j : Fin m =>
    (i.val.choose j.val : R) * (δ.toLinearMap ^ (i.val - j.val)) u
  have det : T.det = u ^ m := by
    rw [T.det_of_isLowerTriangular]
    · simp [T, Module.End.pow_apply]
    · intro i j h
      simp [T, Nat.choose_eq_zero_of_lt (show i.val < j.val from h)]
  unfold wr
  rw [← det, ← Matrix.det_mul]
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, T]
  rw [mul_comm u, iteratedDerivation_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun n =>
      (i.val.choose n : R) * (δ.toLinearMap ^ (i.val - n)) u * (δ.toLinearMap ^ n) (f j))]
  refine Eq.trans ?_ (sum_subset (range_mono i.isLt) ?_)
  · apply sum_congr rfl
    intro n _
    rw [mul_assoc, mul_comm ((δ.toLinearMap ^ n) (f j))]
  · intro n _ hn
    rw [mem_range, not_lt] at hn
    simp [Nat.choose_eq_zero_of_lt (show i.val < n from hn)]

end AbcDConjecture.Vojta.Unbounded.Four.LowGenus
