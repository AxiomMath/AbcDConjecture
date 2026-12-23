/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.Finsupp.Single
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.RiemannSpace
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Jets
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.LocalFrames
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.VectorField
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Wronskian
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Derivation.Basic

/-!
# Choosing an origin for a positive-degree divisor

On a genus-one function field, the Wronskian of independent sections vanishes somewhere
in local frames. A nonzero vector in its residue kernel gives a section vanishing to order
at least the degree at that place. In genus zero, weak Riemann–Roch works at any place.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.LowGenus

open AbcDConjecture.Transcendence (qbar)
open Finsupp (single)
open scoped BigOperators

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F] [IsCurve k F]
  {m : ℕ} {D : Divisor k F}

private theorem determinant_zero [DivisorTheory.{u, v} k]
    (T : Frame D) (hm : 0 < m) (hd : 0 < deg D) (w : F) :
    ∃ P : Place k F, P.res ((T.u P) ^ m * w) = 0 := by
  obtain ⟨P, pos⟩ := exists_coeff_pos (D := m • D + divs w) (by
    rw [map_add, map_nsmul, deg_divs, add_zero, nsmul_eq_mul]
    exact mul_pos (by exact_mod_cast hm) hd)
  refine ⟨P, ?_⟩
  rw [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, divs_apply] at pos
  by_contra ne
  obtain ⟨nz, ord⟩ := P.res_ne_zero_iff.mp ne
  obtain ⟨u0, w0⟩ := mul_ne_zero_iff.mp nz
  rw [P.ord_mul u0 w0, P.ord_pow, T.ord] at ord
  exact pos.ne' ord

private theorem wr_res [PlaceTheory.{u, v} k] (P : Place k F) {δ : Derivation k F F}
    (h : Live δ P) (f : Fin m → F) (hf : ∀ j, P.Reg (f j)) :
    P.res (wr δ f) =
      (Matrix.of fun i j : Fin m ↦ P.res ((δ.toLinearMap ^ (i : ℕ)) (f j))).det := by
  let M := Matrix.of fun i j : Fin m ↦
    (⟨(δ.toLinearMap ^ (i : ℕ)) (f j), h.reg_iteratedDerivation (hf j) i⟩ : P.O)
  rw [show wr δ f = P.O.val M.det from (P.O.val.map_det M).symm]
  exact P.resHom.map_det M

private theorem kernel [PlaceTheory.{u, v} k] (P : Place k F) {δ : Derivation k F F}
    (h : Live δ P) (f : Fin m → F) (hf : ∀ j, P.Reg (f j))
    (hzero : P.res (wr δ f) = 0) :
    ∃ c : Fin m → k, c ≠ 0 ∧
      ∀ i < m, P.res ((δ.toLinearMap ^ i) (∑ j, c j • f j)) = 0 := by
  rw [wr_res P h f hf] at hzero
  obtain ⟨c, ne, eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  refine ⟨c, ne, ?_⟩
  intro i hi
  have reg (j) := h.reg_iteratedDerivation (hf j) i
  rw [map_sum, P.res_sum]
  · have row : (∑ j, P.res ((δ.toLinearMap ^ i) (f j)) * c j) = 0 := congrFun eq ⟨i, hi⟩
    rw [← row]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [map_smul, Algebra.smul_def, P.res_mul (P.reg_algebraMap _) (reg j),
      P.res_algebraMap, mul_comm]
  · intro j _
    rw [map_smul, Algebra.smul_def]
    exact P.reg_mul (P.reg_algebraMap _) (reg j)

private theorem move_live [DivisorTheory.{u, v} k] [CharZero k] (hm : 0 < m) (hd : deg D = m)
    {δ : Derivation k F F} (live : ∀ P, Live δ P)
    (f : Fin m → space D) (li : LinearIndependent k f) :
    ∃ (P : Place k F) (x : F), x ≠ 0 ∧ divs x + D = single P (m : ℤ) := by
  obtain ⟨T⟩ := Frame.exists_frame D
  obtain ⟨P, hzero⟩ := determinant_zero T hm (by omega) (wr δ (fun j ↦ (f j : F)))
  rw [← wr_scale] at hzero
  obtain ⟨c, ne, jet⟩ := kernel P (live P) _ (fun j ↦ T.reg P (f j).property) hzero
  let x := ∑ j, c j • f j
  have x0 : (x : F) ≠ 0 := fun e ↦
    ne (funext (Fintype.linearIndependent_iff.mp li c (Subtype.ext e)))
  refine ⟨P, x, x0, ?_⟩
  symm
  apply eq_of_le_of_deg_eq _ (by simp [hd])
  rw [single_le_divisor ((mem_space_divs x0).mp x.property), Finsupp.add_apply,
    divs_apply, add_comm, ← T.ord_mul P x0]
  apply (live P).vanishing (T.reg P x.property) (mul_ne_zero (T.ne P) x0)
  simpa only [x, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    Finset.mul_sum, mul_smul_comm] using jet

/-- A positive-degree divisor in genus at most one is linearly equivalent to a multiple of
a single place. -/
public theorem move_to_point {F : Type v} [Field F] [Algebra qbar F] [IsCurve qbar F]
    [RiemannRochBounds.{0, v} qbar] {D : Divisor qbar F}
    (hg : genus qbar F ≤ 1) (hm : 0 < m) (hd : deg D = m) :
    ∃ (P : Place qbar F) (x : F), x ≠ 0 ∧ divs x + D = single P (m : ℤ) := by
  rcases (show genus qbar F = 0 ∨ genus qbar F = 1 by omega) with h | h
  · obtain ⟨P⟩ := nonempty_place (k := qbar) F
    obtain ⟨x, ne, hle⟩ := exists_effective (D := D - single P (m : ℤ)) (by simp [hd, h])
    rw [← add_sub_assoc, sub_nonneg] at hle
    exact ⟨P, x, ne, (eq_of_le_of_deg_eq hle (by simp [hd])).symm⟩
  · obtain ⟨δ, live⟩ := exists_velocity h
    have hle : m ≤ ell D := by have := rr_lower D; omega
    let e : Fin m ↪ Fin (ell D) := Fin.castLEEmb hle
    exact move_live hm hd live _
      ((Module.finBasis qbar (space D)).linearIndependent.comp e e.injective)

end AbcDConjecture.Vojta.Unbounded.Four.LowGenus
