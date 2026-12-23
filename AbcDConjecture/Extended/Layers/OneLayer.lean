/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Extended.Layers.Count
public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.Order.Filter.Cofinite
import AbcDConjecture.Extended.Layers.ExtraCharge
import AbcDConjecture.Extended.Layers.MarkedTriple
import AbcDConjecture.Vojta.Unbounded.FieldTerms
import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.DivisorHeight
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.HeightMachine
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.HeightProperties
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorTheory
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.TripleBound
import AbcDConjecture.Vojta.Unbounded.HigherAbc.ExceptionalDegree
import AbcDConjecture.Vojta.Unbounded.HigherAbc.HeightInequality
import AbcDConjecture.Vojta.Unbounded.RamificationMean
import AbcDConjecture.Vojta.Unbounded.SharpHigherAbc
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed

/-! # The single-layer Vojta estimate before inequality (8) -/

namespace AbcDConjecture.Extended

open Transcendence (qbar)
open Transcendence.Arith Filter
open Vojta.Unbounded Vojta.Unbounded.Four
open scoped Topology

private theorem triple_of_input_b : Triple := by
  apply triple
  intro c hc u hu
  obtain ⟨P, _, _, hP, hbound⟩ := sharp_higher_abc 2 le_rfl (c - 1) (sub_pos.mpr hc) 1 le_rfl
  rw [hP rfl] at hbound
  obtain ⟨B, hB⟩ := hbound u hu
  refine ⟨B, fun K _ _ t hs ht ↦ ?_⟩
  have hr : Module.finrank K (ratioField K t) ≤ 1 := by
    simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective
      (f := (ratioField K t).val.toLinearMap) Subtype.val_injective
  have h := hB K K t hs ht (by simp) hr
  rwa [charge_self, add_zero, show 1 + (c - 1) = c by linarith] at h

/-- In the single-layer estimate before inequality (8), the logarithmic slope is the layer's
log-canonical degree divided by the projective degree, with arbitrarily small height error and
uniform additive constant. -/
public theorem one_layer {F ι : Type} [Field F]
    [Algebra qbar F] [IsCurve qbar F] [Finite ι] [Nonempty ι] (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (hgen : IntermediateField.adjoin qbar (Set.range x) = ⊤) (hm : 0 < deg (lineDiv qbar x))
    (S : Finset (Place qbar F)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ᶠ Q : Place qbar F in cofinite,
      (∀ i, Q.res (x i) ∈ (⊥ : IntermediateField ℚ qbar)) →
      ((2 * (genus qbar F : ℝ) - 2 + S.card) / deg (lineDiv qbar x) - δ) *
        projectiveHeight (Q.res ∘ x) ≤ layerCount S Q + C := by
  classical
  have : FunctionFieldTheory.{0, 0} qbar := functionFieldTheory qbar
  have : HeightMachine := heightMachine
  obtain ⟨t, V, ht, hsum, hV, hmarks, hd⟩ := layer_triple S
  let m : ℝ := deg (lineDiv qbar x)
  let a : ℝ := (2 * (genus qbar F : ℝ) - 2 + S.card) / m - δ
  have hm' : 0 < m := Int.cast_pos.mpr hm
  have ha : a * m < (deg (lineDiv qbar t) : ℝ) - deg V := by
    have hd' : 2 * (genus qbar F : ℝ) - 2 + S.card ≤
        (deg (lineDiv qbar t) : ℝ) - deg V := by exact_mod_cast hd
    dsimp only [a]
    rw [sub_mul, div_mul_cancel₀ _ hm'.ne']
    linarith [mul_pos hδ hm']
  -- Choose the coefficient just below one while preserving the strict degree gain.
  obtain ⟨α, hα0, hα1, hdeg⟩ : ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      a * m < α * (deg (lineDiv qbar t) : ℝ) - deg V := by
    have hc : Continuous (fun α : ℝ ↦ α * (deg (lineDiv qbar t) : ℝ) - deg V) :=
      (continuous_id.mul continuous_const).sub continuous_const
    have he : ∀ᶠ α : ℝ in 𝓝[<] 1, a * m < α * (deg (lineDiv qbar t) : ℝ) - deg V :=
      hc.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by simpa using ha))
    obtain ⟨α, hα, h0, h1⟩ := (he.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one))).exists
    exact ⟨α, h0, h1, hα⟩
  obtain ⟨B, hB⟩ := divHt_lower ![lineDiv qbar x, lineDiv qbar t, V] ![-a, α, -1] (by
    simp [Fin.sum_univ_three]
    linear_combination hdeg)
  obtain ⟨X, hX⟩ := divHt_lineDiv x hx
  obtain ⟨T, hT⟩ := divHt_lineDiv t ht
  obtain ⟨K, hK, D, hD⟩ := extra_charge (Set.range x) hgen t ht S V hV hmarks
  have : NumberField K := hK
  obtain ⟨A, hA⟩ := triple_of_input_b α⁻¹ ((one_lt_inv₀ hα0).mpr hα1) 1 zero_lt_one
  refine ⟨|a| * X + α * T - B + α * (A * cost 1 K) + D, ?_⟩
  filter_upwards [hD] with Q hDQ
  intro hQ
  obtain ⟨hmem, hnz, hrad⟩ := hDQ (by rintro f ⟨i, rfl⟩; exact hQ i)
  have hs : ∑ i, (Q.res ∘ t) i = 0 := by
    simp only [Function.comp_apply]
    rw [← Q.res_sum (fun i _ ↦ Q.reg_of_res_ne (hnz i)), hsum, Q.res_zero]
  have habc := mul_le_mul_of_nonneg_left (hA K (Q.res ∘ t) hmem hnz hs) hα0.le
  rw [mul_add, mul_inv_cancel_left₀ hα0.ne'] at habc
  have hb : a * divHt Q (lineDiv qbar x) + (B + divHt Q V) ≤
      α * divHt Q (lineDiv qbar t) := by
    simpa [Fin.sum_univ_three] using hB Q
  -- The coefficient of the generating tuple can have either sign.
  have hxQ : a * (projectiveHeight (Q.res ∘ x) - divHt Q (lineDiv qbar x)) ≤ |a| * X := by
    calc
      _ ≤ |a * (projectiveHeight (Q.res ∘ x) - divHt Q (lineDiv qbar x))| := le_abs_self _
      _ = |a| * |projectiveHeight (Q.res ∘ x) - divHt Q (lineDiv qbar x)| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hX Q) (abs_nonneg _)
  change a * projectiveHeight (Q.res ∘ x) ≤ _
  have htQ : divHt Q (lineDiv qbar t) - projectiveHeight (Q.res ∘ t) ≤ T := (abs_le.mp (hT Q)).2
  linear_combination hb + hxQ + α * htQ + habc + hrad

end AbcDConjecture.Extended
