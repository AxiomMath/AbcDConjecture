/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.VecNotation

/-! # The alternating pair of tangent rows in Theorem 7.1 -/

namespace AbcDConjecture.Extended

/-- For the surface determinant in the proof of Theorem 7.1, one common denominator for all
two-column minors of the tangent rows suffices; one denominator for each entry is not necessary. -/
public theorem det_mem_of_scaled_two_minors
    {K : Type*} [CommRing K] (R : Subring K) (u v w z : Fin 4 → K) (h : K)
    (hu : ∀ a, u a ∈ R) (hz : ∀ a, z a ∈ R)
    (hvw : ∀ a b, h * (v a * w b - v b * w a) ∈ R) :
    h * (Matrix.of ![u, v, w, z]).det ∈ R := by
  have hsign (n : ℕ) : (-1 : K) ^ n ∈ R := R.pow_mem (R.neg_mem R.one_mem) n
  rw [Matrix.det_succ_row_zero, Finset.mul_sum]
  refine R.sum_mem fun a _ => ?_
  rw [mul_left_comm h]
  refine R.mul_mem (R.mul_mem (hsign a) (hu a)) ?_
  rw [Matrix.det_succ_row _ (2 : Fin 3), Finset.mul_sum]
  refine R.sum_mem fun b _ => ?_
  rw [mul_left_comm h]
  refine R.mul_mem (R.mul_mem (hsign ((2 : Fin 3).val + b.val)) (hz (a.succAbove b))) ?_
  rw [Matrix.det_fin_two]
  exact hvw (a.succAbove (b.succAbove 0)) (a.succAbove (b.succAbove 1))

end AbcDConjecture.Extended
