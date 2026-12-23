/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Cost.UpperBasic
public import AbcDConjecture.ABC.Cost.UpperDefs
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Abstract
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Defs
public import AbcDConjecture.Transcendence.Tensor.Layout
public import AbcDConjecture.Transcendence.Tensor.Price
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import AbcDConjecture.ABC.Cost.UpperCold
import AbcDConjecture.ExtendedRiemannHypothesis.Price.Basic
import AbcDConjecture.Transcendence.MatrixApprox.Basic
import AbcDConjecture.Transcendence.MatrixApprox.Defs
import AbcDConjecture.Transcendence.MatrixApprox.Factor
import AbcDConjecture.Transcendence.Tensor.Layout.Restrictions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Matrix prices

A rank factorization gives a layout restriction from an identity matrix, and a
rank witness gives the reverse restriction. This computes the cold price of a
matrix as the wire price at its rank.
-/

namespace AbcDConjecture.ABC.Cost

open AbcDConjecture.ExtendedRiemannHypothesis AbcDConjecture.Transcendence
open AbcDConjecture.Transcendence.Tensor

variable {F X Y X' Y' : Type} [Field F] [Fintype Y]

/-- Left and right multiplication give layout restriction. -/
public theorem res_matrix {S : Type} [Fintype X] (a b : S)
    (A : Matrix X Y F) (B : Matrix X' Y' F)
    (L : Matrix X' X F) (M : Matrix Y Y' F) (h : L * A * M = B) :
    ((Layout.atom a X).prod (Layout.atom b Y)).Res (fun p => A p.1 p.2)
      ((Layout.atom a X').prod (Layout.atom b Y')) (fun p => B p.1 p.2) := by
  subst B
  rw [Layout.res_iff]
  refine ⟨fun p => L p.2.1 p.1.1 * M p.1.2 p.2.2, Layout.Pure.mul ?_ ?_, ?_⟩
  · refine Layout.At.pure (s := a) ?_
    intro p q h
    dsimp only
    rw [h.1.1 rfl, h.2.1 rfl]
  · refine Layout.At.pure (s := b) ?_
    intro p q h
    dsimp only
    rw [h.1.2 rfl, h.2.2 rfl]
  · intro p
    rw [Matrix.mul_assoc, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_left_comm ..))

private theorem one_wire (n : ℕ) :
    (fun p : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) F) p.1 p.2) = wire _ F := by
  ext p
  rw [Matrix.one_apply, wire]
  split_ifs <;> rfl

public theorem eq_zero_of_rank_eq_zero {T : Matrix X Y F} (h : T.rank = 0) : T = 0 := by
  exact MatrixApprox.LowRank.eq_zero (by simp [MatrixApprox.LowRank, h])

variable [Finite X]

public theorem UpperPrice.matrix (R : UpperPrice F) (a b : Plane) (T : Matrix X Y F) :
    R.Cheap ((Layout.atom a X).prod (Layout.atom b Y))
      (fun p => T p.1 p.2) (dist a b * Real.log T.rank) := by
  obtain ⟨L, M, he⟩ := MatrixApprox.factor_rank T
  have h := R.wire a b (Fin T.rank)
  rw [← one_wire, Nat.card_fin] at h
  exact h.res (res_matrix a b 1 T L M (by rw [Matrix.mul_one, he]))

public theorem UpperPrice.matrix_of_rank_le (R : UpperPrice F) (a b : Plane)
    {T : Matrix X Y F} {r : ℝ} (h : T.rank ≤ Real.exp r) :
    R.Cheap ((Layout.atom a X).prod (Layout.atom b Y))
      (fun p => T p.1 p.2) (dist a b * r) := by
  by_cases hz : T.rank = 0
  · rw [eq_zero_of_rank_eq_zero hz]
    exact R.zero ..
  refine (R.matrix a b T).mono (mul_le_mul_of_nonneg_left ?_ dist_nonneg)
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).mpr h

end AbcDConjecture.ABC.Cost
