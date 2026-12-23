/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Trace.Defs
import AbcDConjecture.ABC.Curve.Hurwitz.Reduction
import AbcDConjecture.LinearAlgebra.Determinant.NewtonIdentities
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace test for vanishing on a fiber

For the affine algebra `A` finite free over `k[X]`, pair elements
by taking the trace of the product.

By compatibility of trace with reduction, the elements pairing
into `(X-a)` with everything are exactly those nilpotent modulo
`(X-a)`. In characteristic zero, Newton's identities and Cayley–Hamilton
show that traces of positive powers detect nilpotence of a matrix.
-/

namespace AbcDConjecture.ABC.Curve.Hurwitz.Local

open Polynomial Module

private lemma matrix_nilpotent_iff_trace_pow {K I : Type*} [Field K] [CharZero K]
    [Fintype I] [DecidableEq I] (M : Matrix I I K) :
    IsNilpotent M ↔ ∀ n : ℕ, (M ^ (n + 1)).trace = 0 := by
  constructor
  · intro h n
    exact (Matrix.isNilpotent_trace_of_isNilpotent (h.pow_of_pos (Nat.succ_ne_zero n))).eq_zero
  · intro h
    have hrev (n : ℕ) : M.charpolyRev.coeff (n + 1) = 0 := by
      have hn := AbcDConjecture.LinearAlgebra.Determinant.newton M n
      simp only [h, mul_zero, Finset.sum_const_zero, neg_zero] at hn
      exact (mul_eq_zero.mp hn).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hchar : M.charpoly = X ^ Fintype.card I := by
      ext i
      rw [coeff_X_pow]
      rcases lt_trichotomy i (Fintype.card I) with hi | rfl | hi
      · have hn : Fintype.card I - i - 1 + 1 = Fintype.card I - i := by omega
        have hz : M.charpoly.coeff i = 0 := by
          simpa [hn, ← M.reverse_charpoly, coeff_reverse, M.charpoly_natDegree_eq_dim,
            Nat.sub_sub_self hi.le] using hrev (Fintype.card I - i - 1)
        simp [hz, hi.ne]
      · rw [ite_eq_left rfl, ← M.charpoly_natDegree_eq_dim, M.charpoly_monic.coeff_natDegree]
      · have hz : M.charpoly.coeff i = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rwa [M.charpoly_natDegree_eq_dim])
        simp [hz, hi.ne']
    exact ⟨Fintype.card I, by simpa only [hchar, map_pow, aeval_X] using M.aeval_self_charpoly⟩

variable {k A : Type*} [Field k] [CommRing A] [Algebra k[X] A]

/-- Reduction mod X-a of a multiplication matrix. It vanishes iff the
corresponding element does, as one sees by applying to 1. -/
lemma eval_leftMul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι k[X] A) (a : k) (x : A) :
    (evalRingHom a).mapMatrix (Algebra.leftMulMatrix b x) = 0 ↔
      algebraMap k[X] A (X - C a) ∣ x := by
  rw [RingHom.mapMatrix_apply]
  constructor
  · intro h
    change ∃ y, x = _ * y
    simp_rw [← Algebra.smul_def]
    rw [exists_smul_iff b]
    intro i
    rw [dvd_iff_isRoot]
    change (evalRingHom a) _ = 0
    rw [← mul_one x, ← congrFun (Algebra.leftMulMatrix_mulVec_repr b x 1) i,
      RingHom.map_mulVec, h, Matrix.zero_mulVec, Pi.zero_apply]
  · rintro ⟨y, rfl⟩
    rw [← Algebra.smul_def, map_smul]
    ext i j
    simp

variable [CharZero k] [Module.Free k[X] A] [Module.Finite k[X] A]

lemma trace_pow_test (a : k) (x : A) :
    (∀ i : ℕ, X - C a ∣ Algebra.trace k[X] A (x ^ (i + 1))) ↔
    ∃ n : ℕ, algebraMap k[X] A (X - C a) ∣ x ^ n := by
  classical
  let b := Module.Free.chooseBasis k[X] A
  simp_rw [← eval_leftMul_eq_zero b, map_pow]
  rw [← IsNilpotent, matrix_nilpotent_iff_trace_pow]
  simp_rw [Algebra.trace_eq_matrix_trace b, dvd_iff_isRoot]
  change (∀ i, (evalRingHom a) _ = 0) ↔ _
  simp_rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_pow]

public theorem trace_test (a : k) (x : A) :
    (∀ y : A, X - C a ∣ Algebra.traceForm k[X] A x y) ↔
    ∃ n : ℕ, algebraMap k[X] A (X - C a) ∣ x ^ n := by
  constructor
  · intro h
    exact (trace_pow_test a x).mp fun i => by
      rw [pow_succ']
      exact h (x ^ i)
  · rintro ⟨n, hn⟩ y
    have h : algebraMap k[X] A (X - C a) ∣ (x * y) ^ n := by
      rw [mul_pow]
      exact dvd_mul_of_dvd_left hn _
    rw [Algebra.traceForm_apply]
    simpa using (trace_pow_test a (x * y)).mpr ⟨n, h⟩ 0

end AbcDConjecture.ABC.Curve.Hurwitz.Local
