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
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-! # Normalized Wronskian cofactors

For a zero-sum family, the signed maximal Wronskian minors agree. Dividing each
minor by its own column product leaves a family proportional to the original one.
The normalized minors are unchanged by a common nonzero scaling.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Green

open AbcDConjecture.Vojta.Unbounded.Four.LowGenus (wr wr_scale)
open scoped BigOperators

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  (δ : Derivation k K K) {m : ℕ}

/-- The signed Wronskian minor omitting column `j`, divided by the product of the
remaining functions. -/
def normMinor (y : Fin (m + 1) → K) (j : Fin (m + 1)) : K :=
  (-1 : K) ^ j.val * wr δ (fun i : Fin m ↦ y (j.succAbove i)) /
    ∏ i : Fin m, y (j.succAbove i)

private theorem signedWr_eq {y : Fin (m + 1) → K} (hsum : ∑ j, y j = 0)
    (j l : Fin (m + 1)) :
    (-1 : K) ^ j.val * wr δ (fun i : Fin m ↦ y (j.succAbove i)) =
      (-1 : K) ^ l.val * wr δ (fun i : Fin m ↦ y (l.succAbove i)) := by
  -- Adjoin a first row of sum one. Expanding its determinant gives every signed minor.
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of (Fin.cons (fun j ↦ if j = 0 then 1 else 0)
      (fun (i : Fin m) j ↦ (δ.toLinearMap ^ i.val) (y j)))
  have hrow (i : Fin (m + 1)) (hi : i ≠ 0) : ∑ j, M i j = 0 := by
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i =>
      change ∑ j, (δ.toLinearMap ^ i.val) (y j) = 0
      rw [← map_sum, hsum, map_zero]
  have hfirst : ∑ j, M 0 j = 1 := by
    change (∑ j : Fin (m + 1), if j = 0 then (1 : K) else 0) = 1
    simp
  have hdet (j : Fin (m + 1)) :
      M.det = (-1 : K) ^ j.val * wr δ (fun i : Fin m ↦ y (j.succAbove i)) := by
    rw [Matrix.det_eq_sum_row_mul_submatrix_succAbove_succAbove_det M 0 j hrow,
      hfirst, Fin.val_zero, zero_add, mul_one, Fin.succAbove_zero]
    rfl
  exact (hdet j).symm.trans (hdet l)

/-- In a zero-sum family the normalized minor divided by the omitted function is independent
of the omitted index. -/
theorem normMinor_div_eq {y : Fin (m + 1) → K} (hsum : ∑ j, y j = 0)
    (j l : Fin (m + 1)) : normMinor δ y j / y j = normMinor δ y l / y l := by
  have hprod (j : Fin (m + 1)) : (∏ i : Fin m, y (j.succAbove i)) * y j = ∏ i, y i := by
    rw [mul_comm, ← Fin.prod_univ_succAbove y j]
  simp only [normMinor, div_div, hprod, signedWr_eq δ hsum j l]

/-- The signed normalized minor is unchanged by a common nonzero scaling. -/
theorem normMinor_scale (y : Fin (m + 1) → K) (j : Fin (m + 1)) {u : K} (hu : u ≠ 0) :
    normMinor δ (fun i ↦ u * y i) j = normMinor δ y j := by
  simp only [normMinor, wr_scale, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero _ hu)]

/-- The normalized minor is the signed determinant of the columnwise logarithmic
jet entries. -/
theorem normMinor_eq_det (y : Fin (m + 1) → K) (j : Fin (m + 1)) :
    normMinor δ y j = (-1 : K) ^ j.val *
      (Matrix.of fun i l : Fin m ↦ (δ.toLinearMap ^ i.val) (y (j.succAbove l)) /
        y (j.succAbove l)).det := by
  have hdet := Matrix.det_mul_row (fun l : Fin m ↦ (y (j.succAbove l))⁻¹)
    (Matrix.of fun i l : Fin m ↦ (δ.toLinearMap ^ i.val) (y (j.succAbove l)))
  simp only [Matrix.of_apply] at hdet
  simp only [normMinor, wr, div_eq_mul_inv, mul_comm _ (_⁻¹), hdet, Finset.prod_inv_distrib]
  ac_rfl

/-- With every function nonzero, a normalized minor is nonzero exactly when its
unnormalized Wronskian is. -/
theorem normMinor_ne_zero_iff {y : Fin (m + 1) → K} (hy : ∀ i, y i ≠ 0)
    (j : Fin (m + 1)) :
    normMinor δ y j ≠ 0 ↔ wr δ (fun i : Fin m ↦ y (j.succAbove i)) ≠ 0 := by
  simp [normMinor, Finset.prod_ne_zero_iff, hy]

/-- Nonvanishing of one normalized minor propagates to every omitted index. -/
theorem normMinor_ne_zero_of_ne_zero {y : Fin (m + 1) → K} (hsum : ∑ j, y j = 0)
    (hy : ∀ j, y j ≠ 0) {j : Fin (m + 1)} (hj : normMinor δ y j ≠ 0)
    (l : Fin (m + 1)) : normMinor δ y l ≠ 0 := by
  intro hl
  apply div_ne_zero hj (hy j)
  rw [normMinor_div_eq δ hsum j l, hl, zero_div]

private theorem wr_succ_of_eq_one {g : Fin (m + 1) → K} (h₀ : g 0 = 1) :
    wr δ g = wr δ (fun i : Fin m ↦ δ (g i.succ)) := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of fun i j ↦ (δ.toLinearMap ^ i.val) (g j)
  change M.det = _
  have hcol (i : Fin m) : M i.succ 0 = 0 := by
    change (δ.toLinearMap ^ (i.val + 1)) (g 0) = 0
    simp [pow_succ, h₀, Module.End.mul_apply, Derivation.coeFn_coe]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have htop : M 0 0 = 1 := h₀
  simp only [Fin.val_zero, pow_zero, htop, mul_one, one_mul, hcol, mul_zero,
    zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero, wr]
  rfl

/-- The differential-field Wronskian criterion: independence over the full field of
constants forces a nonzero Wronskian. -/
theorem wr_ne_zero_of_linearIndependent
    (hconst : ∀ x : K, δ x = 0 → ∃ a : k, algebraMap k K a = x)
    {f : Fin m → K} (hf : LinearIndependent k f) : wr δ f ≠ 0 := by
  induction m with
  | zero => simp [wr]
  | succ n ih =>
    have hf₀ : f 0 ≠ 0 := hf.ne_zero 0
    let g (i : Fin (n + 1)) : K := (f 0)⁻¹ * f i
    have hg₀ : g 0 = 1 := inv_mul_cancel₀ hf₀
    have hg : LinearIndependent k g := by
      refine Fintype.linearIndependent_iff.mpr fun c hc ↦
        Fintype.linearIndependent_iff.mp hf c ?_
      apply (mul_eq_zero.mp ?_).resolve_left (inv_ne_zero hf₀)
      simpa only [g, Algebra.smul_def, mul_left_comm, ← Finset.mul_sum] using hc
    have hd : LinearIndependent k (fun i : Fin n ↦ δ (g i.succ)) := by
      refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
      obtain ⟨a, ha⟩ := hconst (∑ i : Fin n, c i • g i.succ) (by
        change δ.toLinearMap (∑ i : Fin n, c i • g i.succ) = 0
        simpa only [map_sum, map_smul, Derivation.coeFn_coe] using hc)
      let b : Fin (n + 1) → k := Fin.cons (-a) c
      have hrel : ∑ i, b i • g i = 0 := by
        rw [Fin.sum_univ_succ, hg₀]
        change (-a) • (1 : K) + ∑ i : Fin n, c i • g i.succ = 0
        rw [← ha, Algebra.smul_def, map_neg, mul_one, neg_add_cancel]
      intro i
      exact Fintype.linearIndependent_iff.mp hg b hrel i.succ
    have hwr : wr δ g ≠ 0 := by rw [wr_succ_of_eq_one δ hg₀]; exact ih hd
    rw [show wr δ g = (f 0)⁻¹ ^ (n + 1) * wr δ f from wr_scale δ f _] at hwr
    exact fun h ↦ hwr (by rw [h, mul_zero])

/-- Independence of one omitted family over the full field of constants implies
nonvanishing of all normalized minors of a nonzero zero-sum family. -/
theorem normMinor_ne_zero_of_linearIndependent {y : Fin (m + 1) → K}
    (hsum : ∑ j, y j = 0) (hy : ∀ j, y j ≠ 0)
    (hconst : ∀ x : K, δ x = 0 → ∃ a : k, algebraMap k K a = x)
    {j : Fin (m + 1)} (hj : LinearIndependent k (fun i : Fin m ↦ y (j.succAbove i)))
    (l : Fin (m + 1)) : normMinor δ y l ≠ 0 :=
  normMinor_ne_zero_of_ne_zero δ hsum hy
    ((normMinor_ne_zero_iff δ hy j).mpr (wr_ne_zero_of_linearIndependent δ hconst hj)) l

end AbcDConjecture.Green
