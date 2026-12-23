/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import AbcDConjecture.Geometry.CancellationLine
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Order.RelClasses
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # The affine chart of an integer four-term relation -/

public section

namespace AbcDConjecture.Arithmetic

open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Vojta.Unbounded.Four

/-- Dividing by the first entry puts a primitive four-term relation with no vanishing proper
subsum in the affine chart, outside the coordinate hyperplanes and the three cancellation lines. -/
theorem exists_fourTerm_chart (x : Fin 4 → ℤ)
    (hprim : IsPrimitiveRelation Finset.univ x) (hsub : NoVanishingSubsum Finset.univ x) :
    ∃ y : Fin 2 → qbar, U y ∧
      (∀ i, coords y i = algebraMap ℚ qbar ((x 0 : ℚ)⁻¹ * x i)) ∧
      ∀ p : Poly, fourTermCancellationLine p → y ∉ locus p := by
  let v (i : Fin 4) : ℚ := (x 0 : ℚ)⁻¹ * x i
  let y : Fin 2 → qbar := fun i ↦ algebraMap ℚ qbar (![x 1 / (x 0 : ℚ), x 2 / (x 0 : ℚ)] i)
  have hx (i : Fin 4) : (x i : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (hprim.1 i (Finset.mem_univ i))
  have hfirst : v 0 = 1 := inv_mul_cancel₀ (hx 0)
  have hsumZ := hprim.2.1
  rw [Fin.sum_univ_four] at hsumZ
  have hsumQ : (x 0 : ℚ) + x 1 + x 2 + x 3 = 0 := by exact_mod_cast hsumZ
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by
    simp only [v, ← mul_add, hsumQ, mul_zero]
  have hlast : -1 - v 1 - v 2 = v 3 := by
    linear_combination hfirst - hsum
  have hy0 : y 0 = algebraMap ℚ qbar (v 1) := by
    change algebraMap ℚ qbar (x 1 / (x 0 : ℚ)) = _
    rw [div_eq_inv_mul]
  have hy1 : y 1 = algebraMap ℚ qbar (v 2) := by
    change algebraMap ℚ qbar (x 2 / (x 0 : ℚ)) = _
    rw [div_eq_inv_mul]
  have hcoords (i : Fin 4) : coords y i = algebraMap ℚ qbar (v i) := by
    fin_cases i
    · change 1 = algebraMap ℚ qbar (v 0)
      rw [hfirst, map_one]
    · exact hy0
    · exact hy1
    · change -1 - y 0 - y 1 = algebraMap ℚ qbar (v 3)
      simpa only [map_sub, map_neg, map_one, ← hy0, ← hy1] using
        congrArg (algebraMap ℚ qbar) hlast
  have hmap {a : ℚ} : algebraMap ℚ qbar a ≠ 0 ↔ a ≠ 0 :=
    map_ne_zero_iff (algebraMap ℚ qbar) (algebraMap ℚ qbar).injective
  refine ⟨y, fun i ↦ ?_, hcoords, ?_⟩
  · rw [hcoords]
    exact hmap.mpr (mul_ne_zero (inv_ne_zero (hx 0)) (hx i))
  have hadd (i j : Fin 4) (hij : i ≠ j) : coords y i + coords y j ≠ 0 := by
    have hproper : ({i, j} : Finset (Fin 4)) ⊂ Finset.univ := by
      refine ssubset_of_subset_of_ne (Finset.subset_univ _) fun h ↦ ?_
      simpa [Finset.card_pair hij, Finset.card_fin] using congrArg Finset.card h
    have hpair : x i + x j ≠ 0 := by
      simpa only [Finset.sum_pair hij] using hsub {i, j} (by simp) hproper
    rw [hcoords, hcoords, ← map_add, hmap]
    dsimp only [v]
    rw [← mul_add, ← Int.cast_add]
    exact mul_ne_zero (inv_ne_zero (hx 0)) (Int.cast_ne_zero.mpr hpair)
  intro p hp hy
  have heval : MvPolynomial.eval y p = 0 := hy.2
  rcases hp with rfl | rfl | rfl
  · apply hadd 0 1 (by decide)
    change 1 + y 0 = 0
    simpa only [map_add, map_one, MvPolynomial.eval_X] using heval
  · apply hadd 0 2 (by decide)
    change 1 + y 1 = 0
    simpa only [map_add, map_one, MvPolynomial.eval_X] using heval
  · apply hadd 1 2 (by decide)
    change y 0 + y 1 = 0
    simpa only [map_add, MvPolynomial.eval_X] using heval

end AbcDConjecture.Arithmetic
