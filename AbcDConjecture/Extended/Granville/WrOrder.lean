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
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Derivation.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Wronskian order loss at a place for Proposition 6.1 -/

public section

namespace AbcDConjecture.Extended.Granville

open Vojta.Unbounded.Four Vojta.Unbounded.Four.LowGenus

/-- The order of a finite product of nonzero functions is the sum of their orders. -/
private theorem ord_prod {k F ι : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)
    (s : Finset ι) (f : ι → F) (hf : ∀ i ∈ s, f i ≠ 0) :
    P.ord (∏ i ∈ s, f i) = ∑ i ∈ s, P.ord (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, P.ord_mul (hf i (Finset.mem_insert_self i s))
      (Finset.prod_ne_zero_iff.mpr hs), ih hs]

/-- In the Wronskian lower bound for Proposition 6.1, each successive derivative costs at most
one order in each nonzero determinant term. -/
theorem wr_order_lower {k F : Type*} [Field k] [Field F]
    [Algebra k F] (P : Place k F) (D : Derivation k F F)
    (hD : ∀ z, D z ≠ 0 → P.ord z - 1 ≤ P.ord (D z)) {n : ℕ} (y : Fin n → F)
    (hy : ∀ j, y j ≠ 0) (hW : wr D y ≠ 0) :
    (∑ j, P.ord (y j)) - (n.choose 2 : ℤ) ≤ P.ord (wr D y) := by
  classical
  have hjet (a : ℕ) (j : Fin n) : (D.toLinearMap ^ a) (y j) = 0 ∨
      P.ord (y j) - (a : ℤ) ≤ P.ord ((D.toLinearMap ^ a) (y j)) := by
    induction a with
    | zero => exact .inr (by simp)
    | succ a ih =>
      rw [Module.End.iterate_succ', LinearMap.comp_apply]
      change D ((D.toLinearMap ^ a) (y j)) = 0 ∨
        P.ord (y j) - (↑(a + 1) : ℤ) ≤ P.ord (D ((D.toLinearMap ^ a) (y j)))
      by_cases hz : D ((D.toLinearMap ^ a) (y j)) = 0
      · exact .inl hz
      have hprev : (D.toLinearMap ^ a) (y j) ≠ 0 := by
        intro h
        exact hz (by rw [h, map_zero])
      have h₁ := ih.resolve_left hprev
      have h₂ := hD _ hz
      exact .inr (by omega)
  obtain ⟨u, hu, huo⟩ := P.exists_ord_eq 1
  let g : Fin n → F := fun i ↦ u ^ i.val
  have hg (i : Fin n) : g i ≠ 0 := pow_ne_zero _ hu
  have hgo (i : Fin n) : P.ord (g i) = i.val := by
    change P.ord (u ^ i.val) = i.val
    rw [P.ord_pow, huo, mul_one]
  let A : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ (D.toLinearMap ^ i.val) (y j)
  let B : Matrix (Fin n) (Fin n) P.O := Matrix.of fun i j ↦
    ⟨g i * A i j / y j, by
      change P.Reg (g i * A i j / y j)
      by_cases hz : A i j = 0
      · simp [hz]
      have h := (hjet i.val j).resolve_left hz
      rw [P.reg_div_iff (mul_ne_zero (hg i) hz) (hy j), P.ord_mul (hg i) hz, hgo]
      change P.ord (y j) ≤ (i.val : ℤ) + P.ord ((D.toLinearMap ^ i.val) (y j))
      omega⟩
  let f : P.O →+* F := P.O.val.toRingHom
  have hB : f.mapMatrix B * Matrix.diagonal y = Matrix.diagonal g * A := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact div_mul_cancel₀ (g i * A i j) (hy j)
  have hsum : (∑ i : Fin n, i.val) = n.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i), Finset.sum_range_id, Nat.choose_two_right]
  have hdet : f B.det * (∏ j, y j) = u ^ n.choose 2 * wr D y := by
    have h := congrArg Matrix.det hB
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      ← RingHom.map_det] at h
    change _ = (∏ i : Fin n, u ^ i.val) * wr D y at h
    rwa [Finset.prod_pow_eq_pow_sum, hsum] at h
  have hyprod : (∏ j, y j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hy j)
  have hBne : f B.det ≠ 0 := by
    intro h
    rw [h, zero_mul] at hdet
    exact mul_ne_zero (pow_ne_zero _ hu) hW hdet.symm
  have hreg : 0 ≤ P.ord (f B.det) := B.det.property
  have h := congrArg P.ord hdet
  rw [P.ord_mul hBne hyprod, P.ord_mul (pow_ne_zero _ hu) hW,
    ord_prod P _ _ (fun j _ ↦ hy j), P.ord_pow, huo, mul_one] at h
  omega

end AbcDConjecture.Extended.Granville
