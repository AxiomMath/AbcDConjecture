/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.LogDet.Rows
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import AbcDConjecture.Geometry.LogDet.Relation
import AbcDConjecture.Geometry.LogDet.RowGauge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.Derivation.Basic

/-! # The common cofactor and its two scaling weights -/

public section

open scoped BigOperators

namespace AbcDConjecture.LogDet

private theorem sum_row_eq_zero {k K H J : Type*} [Field k] [Field K] [Algebra k K]
    [Fintype J] (D : H → Derivation k K K) {x : J → K} {c : J → k}
    (hc : c ∈ relations k x) (w : List H) : ∑ j, row D x c w j = 0 := by
  induction w with
  | nil =>
    change Fintype.linearCombination k x c = 0 at hc
    simpa only [Fintype.linearCombination_apply, row, List.foldr_nil] using hc
  | cons i w ih =>
    simp only [row, List.foldr_cons, ← (D i).map_smul, ← map_sum]
    exact (congrArg (D i) ih).trans (map_zero (D i))

private theorem det_eq_prod_of_length {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (A : Matrix ι ι K) (l : ι → ℕ) (hA : ∀ i j, i ≠ j → l i ≤ l j → A i j = 0) :
    A.det = ∏ i, A i i := by
  classical
  rw [Matrix.det_apply, Fintype.sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro σ hσ
    -- The total length is permutation-invariant, so not every moved index can gain length.
    obtain ⟨i, hi, hle⟩ : ∃ i, σ i ≠ i ∧ l (σ i) ≤ l i := by
      by_contra! h
      obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := by
        by_contra! hfix
        exact hσ (Equiv.ext hfix)
      have hlt : (∑ i, l i) < ∑ i, l (σ i) := by
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ _, h j hj⟩
        by_cases he : σ i = i
        · simp [he]
        · exact (h i he).le
      exact hlt.ne (Equiv.sum_comp σ l).symm
    rw [Finset.prod_eq_zero (f := fun j ↦ A (σ j) j) (Finset.mem_univ i) (hA (σ i) i hi hle),
      smul_zero]

/-- The common signed minor never vanishes; multiplying the functions and all the derivations
by nonzero scalars changes the determinant by the indicated powers. -/
theorem minor_relative {k K H : Type*} [Field k] [Field K]
    [Algebra k K] {n : ℕ} (x : Fin (n + 1) → K) (D : H → Derivation k K K)
    (c : Fin n → Fin (n + 1) → k) (w : Fin n → List H) (hc : ∀ a, c a ∈ relations k x)
    (hli : LinearIndependent K (fun a ↦ row D x (c a) (w a)))
    (hf : ∀ l, Submodule.span K {v | ∃ a, (w a).length ≤ l ∧ row D x (c a) (w a) = v} =
      filtration D x l) :
    (∀ i, minor D x c w i = minor D x c w 0) ∧ minor D x c w 0 ≠ 0 ∧
      ∀ b h : K, b ≠ 0 → h ≠ 0 → ∀ i, minor (fun j ↦ h • D j) (b • x) c w i =
        b ^ n * h ^ (∑ a, (w a).length) * minor D x c w i := by
  classical
  let r (a : Fin n) := row D x (c a) (w a)
  let M : Matrix (Fin n) (Fin (n + 1)) K := Matrix.of r
  let B (i : Fin (n + 1)) := M.submatrix id i.succAbove
  have hsum (a : Fin n) : ∑ j, r a j = 0 := sum_row_eq_zero D (hc a) (w a)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hd : (B i).det = (-1 : K) ^ i.val * (B 0).det := by
      have he := Matrix.submatrix_succAbove_det_eq_negOnePow_submatrix_succAbove_det'
        M hsum i 0
      simpa only [Fin.val_zero, Nat.cast_zero, sub_zero, Units.smul_def, zsmul_eq_mul,
        Int.coe_negOnePow_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one] using he
    change (-1 : K) ^ i.val * (B i).det = (-1 : K) ^ (0 : Fin (n + 1)).val * (B 0).det
    rw [hd, ← mul_assoc, ← mul_pow]
    simp
  · change (-1 : K) ^ (0 : Fin (n + 1)).val * (B 0).det ≠ 0
    simp only [Fin.val_zero, pow_zero, one_mul]
    apply Matrix.nonsingular_iff_det_ne_zero.mp
    apply Matrix.Nonsingular.of_linearIndependent_row
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- The remaining coordinates determine the deleted coordinate by the zero-sum relation.
    let v := ∑ a, g a • r a
    have hrest (j : Fin n) : v j.succ = 0 := by
      have hj := congrFun hg j
      simpa only [v, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Matrix.row,
        B, Matrix.submatrix_apply, id_eq, M, Matrix.of_apply, Fin.succAbove_zero] using hj
    have hvsum : ∑ j, v j = 0 := by
      simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero]
    have hv0 : v 0 = 0 := by
      simpa only [Fin.sum_univ_succ, hrest, Finset.sum_const_zero, add_zero] using hvsum
    exact Fintype.linearIndependent_iff.mp hli g (funext (Fin.cases hv0 hrest))
  · intro b h _ _
    let l (a : Fin n) := (w a).length
    let d (a : Fin n) := b * h ^ l a
    let r' (a : Fin n) := row (fun j ↦ h • D j) (b • x) (c a) (w a)
    have hex (a : Fin n) : ∃ e : Fin n → K, ∑ j, e j • (if l j < l a then r j else 0) =
        r' a - d a • r a := by
      apply (Submodule.mem_span_range_iff_exists_fun K).mp
      refine (Submodule.span_le.mpr ?_) (row_gauge D x (c a) (w a) b h)
      rintro _ ⟨u, hu, rfl⟩
      have hm : row D x (c a) u ∈ filtration D x u.length :=
        Submodule.subset_span ⟨c a, hc a, u, le_rfl, rfl⟩
      rw [← hf] at hm
      refine Submodule.span_mono ?_ hm
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨j, ite_eq_left (hj.trans_lt hu)⟩
    choose e he using hex
    let E : Matrix (Fin n) (Fin n) K := Matrix.of fun a j ↦ if l j < l a then e a j else 0
    let A := Matrix.diagonal d + E
    have hdiag (a : Fin n) : A a a = d a := by
      simp [A, E, Matrix.add_apply]
    have hdet : A.det = b ^ n * h ^ (∑ a, (w a).length) := by
      rw [det_eq_prod_of_length A l, Finset.prod_congr rfl (fun a _ ↦ hdiag a)]
      · simp only [d, l, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
      · intro a j hne hle
        simp [A, E, Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, not_lt_of_ge hle]
    intro i
    have hmat : (Matrix.of fun a j ↦ r' a (i.succAbove j)) = A * B i := by
      ext a j
      change r' a (i.succAbove j) = ((Matrix.diagonal d + E) * B i) a j
      rw [add_mul, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_apply]
      have hj := congrFun (he a) (i.succAbove j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hj
      rw [add_comm]
      refine (sub_eq_iff_eq_add.mp hj.symm).trans ?_
      apply congrArg (· + d a * r a (i.succAbove j))
      apply Fintype.sum_congr
      intro t
      by_cases ht : l t < l a <;> simp [E, B, M, ht]
    change (-1 : K) ^ i.val * (Matrix.of fun a j ↦ r' a (i.succAbove j)).det =
      b ^ n * h ^ (∑ a, (w a).length) * ((-1 : K) ^ i.val * (B i).det)
    rw [hmat, Matrix.det_mul, hdet]
    ac_rfl

end AbcDConjecture.LogDet
