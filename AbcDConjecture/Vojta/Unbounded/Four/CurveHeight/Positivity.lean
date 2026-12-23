/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.DivisorHeight
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.RingTheory.Algebraic.Defs
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.RiemannSpace
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Hom.Monoid
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.Linarith.Frontend

/-!
# Lower bounds for heights of positive-degree real combinations

Scale and round a real combination of divisors to an integral divisor of degree at least the
genus, so it is linearly equivalent to an effective divisor. One-sided rounding compares
heights without assuming uniform bounds for the individual terms.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.CurveHeight

universe u v w

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
variable {ι : Type w} [Fintype ι]

private def rounded (D : ι → Divisor k F) (c : ι → ℝ) (N : ℝ) : Divisor k F :=
  ∑ i, (⌊N * c i⌋ • D i - |D i|)

private lemma rounded_one (f : Divisor k F →+ ℝ) (hf : Monotone f) (D : Divisor k F) (x : ℝ) :
    x * f D - f (⌊x⌋ • D - |D|) ∈ Set.Icc 0 (2 * f |D|) := by
  have h : |f D| ≤ f |D| :=
    max_le (hf (le_abs_self _)) (by rw [← map_neg]; exact hf (neg_le_abs _))
  have h' : |(x - ⌊x⌋) * f D| ≤ f |D| := by
    change |Int.fract x * f D| ≤ f |D|
    rw [abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans h
  rw [Set.mem_Icc, map_sub, map_zsmul, zsmul_eq_mul]
  obtain ⟨hl, hr⟩ := abs_le.mp h'
  constructor
  · linarith only [hl]
  · linarith only [hr]

private lemma rounded_estimate (D : ι → Divisor k F) (c : ι → ℝ) (N : ℝ)
    (f : Divisor k F →+ ℝ) (hf : Monotone f) :
    N * (∑ i, c i * f (D i)) - f (rounded D c N) ∈ Set.Icc 0 (∑ i, 2 * f |D i|) := by
  rw [Finset.mul_sum, rounded, map_sum, ← Finset.sum_sub_distrib]
  simp_rw [← mul_assoc]
  exact ⟨Finset.sum_nonneg fun _ _ ↦ (rounded_one f hf _ _).1,
    Finset.sum_le_sum fun _ _ ↦ (rounded_one f hf _ _).2⟩

private lemma choose_scale (D : ι → Divisor k F) (c : ι → ℝ)
    (hD : 0 < ∑ i, c i * deg (D i)) :
    ∃ N : ℝ, 0 < N ∧ (genus k F : ℤ) ≤ deg (rounded D c N) := by
  let d : Divisor k F →+ ℝ := (Int.castAddHom ℝ).comp deg
  have hd : Monotone d := fun _ _ h ↦ Int.cast_le.mpr (deg_mono h)
  change 0 < ∑ i, c i * d (D i) at hD
  obtain ⟨N, hn⟩ := exists_gt (max (0 : ℝ)
    ((genus k F + ∑ i, 2 * d |D i|) / ∑ i, c i * d (D i)))
  obtain ⟨hn, hN⟩ := max_lt_iff.mp hn
  have h := (rounded_estimate D c N d hd).2
  have h' : genus k F ≤ d (rounded D c N) :=
    le_of_add_le_add_right (((div_lt_iff₀ hD).mp hN).le.trans (sub_le_iff_le_add'.mp h))
  change genus k F ≤ (deg (rounded D c N) : ℝ) at h'
  exact ⟨N, hn, by exact_mod_cast h'⟩

/-- A real linear combination of divisor heights is uniformly bounded below if its degree
combination is positive. -/
public lemma divHt_lower [IsCurve k F] [RiemannRochBounds.{u, v} k]
    [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (D : ι → Divisor k F) (c : ι → ℝ) (hD : 0 < ∑ i, c i * deg (D i)) :
    ∃ C, ∀ P : Place k F, C ≤ ∑ i, c i * divHt P (D i) := by
  obtain ⟨N, hn, hN⟩ := choose_scale D c hD
  obtain ⟨x, _, hx⟩ := exists_effective hN
  obtain ⟨C, hC⟩ := divHt_divs (k := k) x
  refine ⟨-C / N, fun P ↦ (div_le_iff₀' hn).mpr ?_⟩
  have hm : Monotone (divHt P) :=
    (monotone_iff_map_nonneg _).mpr fun _ h ↦ divHt_nonneg P h
  apply le_trans _ (sub_nonneg.mp (rounded_estimate D c N (divHt P) hm).1)
  have h := divHt_nonneg P hx
  rw [map_add] at h
  exact (neg_le_neg (le_of_abs_le (hC P))).trans (neg_le_iff_add_nonneg'.mpr h)

end AbcDConjecture.Vojta.Unbounded.Four.CurveHeight
