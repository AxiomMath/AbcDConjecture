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
public import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
public import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.HeightProperties
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.Sufficiency.CurveEstimateStatement
import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
import AbcDConjecture.Vojta.Unbounded.FieldCost
import AbcDConjecture.Vojta.Unbounded.FieldTerms
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.DivisorHeight
import AbcDConjecture.Vojta.Unbounded.Four.EvaluationField
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
import AbcDConjecture.Vojta.Unbounded.Four.RadicalExtension
import AbcDConjecture.Vojta.Unbounded.Four.Sufficiency.CompositumCost
import AbcDConjecture.Vojta.Unbounded.Four.Sufficiency.MarkedTriple
import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Curve sufficiency from the three-term inequality

The strict degree inequality lets us compare the height of the generating tuple with the
height of a marked abc triple, minus the height of its extra marking divisor. Off a finite
set, adjoining a fixed number field suffices to evaluate the triple and apply the three-term
inequality. The radical comparison pays for the extra marks with the same divisor height,
which cancels. The field-cost bound absorbs the fixed extension and the finitely many
excluded evaluations.
-/

namespace AbcDConjecture.Vojta.Unbounded.Four

open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Transcendence.Arith (projectiveHeight)
open Filter

open scoped Topology in
private theorem shrink {m c d e : ℝ} (h : m < c * (d - e)) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ m < c * (α * d - e) := by
  have cont : Continuous (fun α : ℝ ↦ c * (α * d - e)) :=
    continuous_const.mul ((continuous_id.mul continuous_const).sub continuous_const)
  have H : ∀ᶠ α : ℝ in 𝓝[<] 1, m < c * (α * d - e) :=
    cont.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by simpa))
  obtain ⟨α, ha, h0, h1⟩ := (H.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one))).exists
  exact ⟨α, h0, h1, ha⟩

private theorem triple_form (H : Triple) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {u : ℝ} (hu : 0 < u) :
    ∃ B : ℝ, ∀ (E : IntermediateField ℚ qbar) [NumberField E] (t : Fin 3 → qbar),
      (∀ i, t i ∈ E) → (∀ i, t i ≠ 0) → ∑ i, t i = 0 →
      α * projectiveHeight t ≤ rad E t + B * cost u E := by
  obtain ⟨C, hC⟩ := H α⁻¹ ((one_lt_inv₀ h0).mpr h1) u hu
  refine ⟨α * C, ?_⟩
  intro E _ t hmem ht hs
  apply (mul_le_mul_of_nonneg_left (hC E t hmem ht hs) h0.le).trans
  rw [mul_add, mul_inv_cancel_left₀ h0.ne', mul_assoc]

variable {F ι κ : Type} [Field F] [Algebra qbar F] [IsCurve qbar F]
variable [Finite ι] [Finite κ] [Nonempty ι] [Nonempty κ]

private theorem compare [HeightMachine] (x : ι → F) (t : Fin 3 → F)
    (hx : ∀ i, x i ≠ 0) (ht : ∀ i, t i ≠ 0)
    (V : Divisor qbar F) {c : ℝ} (hc : 0 < c)
    (h : (deg (lineDiv qbar x) : ℝ) < c * (deg (lineDiv qbar t) - (deg V : ℝ))) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ A, ∀ P : Place qbar F,
      projectiveHeight (P.res ∘ x) ≤ c * (α * projectiveHeight (P.res ∘ t) - divHt P V) + A := by
  obtain ⟨α, h0, h1, ha⟩ := shrink h
  obtain ⟨B, hB⟩ :=
    divHt_lower ![lineDiv qbar x, lineDiv qbar t, V] ![-1, c * α, -c] (by
      simp [Fin.sum_univ_three]
      linear_combination ha)
  obtain ⟨X, hX⟩ := divHt_lineDiv x hx
  obtain ⟨T, hT⟩ := divHt_lineDiv t ht
  refine ⟨α, h0, h1, X + c * α * T - B, fun P ↦ ?_⟩
  have hb := hB P
  simp [Fin.sum_univ_three] at hb
  simp only [Function.comp_def]
  linear_combination hb + (abs_le.mp (hX P)).1 + c * α * (abs_le.mp (hT P)).2

private theorem curve_eventually [FunctionFieldTheory.{0, 0} qbar] [HeightMachine] (H : Triple)
    (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (hgen : IntermediateField.adjoin qbar (Set.range x) = ⊤)
    (z : κ → F) (hz : ∀ i, z i ≠ 0)
    {c : ℝ} (hc : 0 < c)
    (h : (deg (lineDiv qbar x) : ℝ) <
      c * (2 * (genus qbar F : ℝ) - 2 + (marks qbar z).ncard))
    {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, ∀ᶠ P : Place qbar F in cofinite,
      ∀ (E : IntermediateField ℚ qbar) [NumberField E],
      (∀ i, P.res (x i) ∈ E) → (∀ i, P.res (z i) ∈ E) →
      projectiveHeight (P.res ∘ x) ≤ c * rad E (P.res ∘ z) + C * cost u E := by
  classical
  obtain ⟨t, V, ht, hs, hV, hm, hd⟩ := exists_marked_triple (k := qbar) z
  obtain ⟨α, h0, h1, A, hA⟩ :=
    compare x t hx ht V hc (h.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hc.le))
  obtain ⟨B, hB⟩ := triple_form H h0 h1 (half_pos hu)
  obtain ⟨s, D, hD⟩ := rad_compare t z ht hz V hV hm
  obtain ⟨k, _, hk⟩ := HeightMachine.res_mem _ hgen (s ∪ Finset.univ.image t)
  obtain ⟨M, hM⟩ := bound_sup_cost k hu
  refine ⟨|A + c * D| + c * |B| * M, ?_⟩
  have et : ∀ᶠ P : Place qbar F in cofinite, ∀ i, P.res (t i) ≠ 0 :=
    eventually_all.mpr fun i ↦ eventually_res_ne_zero (ht i)
  have ez : ∀ᶠ P : Place qbar F in cofinite, ∀ i, P.res (z i) ≠ 0 :=
    eventually_all.mpr fun i ↦ eventually_res_ne_zero (hz i)
  filter_upwards [hD, hk, et, ez] with P hDP hmem htP hzP
  intro E _ hEx hEz
  let L := E ⊔ k
  let : NumberField L := {}
  have hEL : E ≤ L := le_sup_left
  specialize hmem L le_sup_right (by rintro _ ⟨i, rfl⟩; exact hEL (hEx i))
  specialize hB L (P.res ∘ t)
    (fun i ↦ hmem _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem t (Finset.mem_univ i)))) htP
    (by
      simp only [Function.comp_apply]
      rw [← P.res_sum (fun i _ ↦ P.reg_of_res_ne (htP i)), hs, P.res_zero])
  have count : rad L (P.res ∘ t) ≤ rad E (P.res ∘ z) + divHt P V + D :=
    (hDP L (fun _ h ↦ hmem _ (Finset.mem_union_left _ h))).trans
      (add_le_add_left (add_le_add_left (rad_anti hEL hEz hzP) _) _)
  have term : B * cost (u / 2) L ≤ |B| * (M * cost u E) :=
    mul_le_mul (le_abs_self _) (hM E) (cost_pos _ _).le (abs_nonneg _)
  have slack := (le_abs_self (A + c * D)).trans
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_cost E hu.le))
  linear_combination hA P + c * (hB + count + term) + slack

private theorem curve_estimate [FunctionFieldTheory.{0, 0} qbar] [HeightMachine] (H : Triple)
    (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (hgen : IntermediateField.adjoin qbar (Set.range x) = ⊤)
    (z : κ → F) (hz : ∀ i, z i ≠ 0)
    {c : ℝ} (hc : 0 < c)
    (h : (deg (lineDiv qbar x) : ℝ) <
      c * (2 * (genus qbar F : ℝ) - 2 + (marks qbar z).ncard))
    {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, ∀ (P : Place qbar F) (E : IntermediateField ℚ qbar) [NumberField E],
      (∀ i, P.res (x i) ∈ E) → (∀ i, P.res (z i) ∈ E) →
      projectiveHeight (P.res ∘ x) ≤ c * rad E (P.res ∘ z) + C * cost u E := by
  obtain ⟨A, hA⟩ := curve_eventually H x hx hgen z hz hc h hu
  obtain ⟨B, hB⟩ :=
    ((eventually_cofinite.mp hA).image (fun P ↦ projectiveHeight (P.res ∘ x))).bddAbove
  refine ⟨max A |B|, ?_⟩
  intro P E _ hEx hEz
  by_cases hp : projectiveHeight (P.res ∘ x) ≤ c * rad E (P.res ∘ z) + A * cost u E
  · exact hp.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (cost_pos _ _).le) _)
  have hb : projectiveHeight (P.res ∘ x) ≤ B := hB ⟨P, fun hh ↦ hp (hh E hEx hEz), rfl⟩
  calc
    _ ≤ |B| := hb.trans (le_abs_self _)
    _ ≤ |B| * cost u E := le_mul_of_one_le_right (abs_nonneg _) (one_le_cost E hu.le)
    _ ≤ max A |B| * cost u E :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (cost_pos _ _).le
    _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hc.le (rad_nonneg _ _))

/-- The three-term inequality implies the four-term height estimate on curves satisfying
one of the two strict numerical conditions. -/
public theorem suff [FunctionFieldTheory.{0, 0} qbar] [HeightMachine] (H : Triple) :
    Sufficiency := by
  intro F _ _ _ x hx hgen c hc h u hu
  rcases h with g | d
  · let z : Unit → F := fun _ ↦ 1
    let a := |(deg (lineDiv qbar x) : ℝ)| + 1
    have ha : 0 < a := by unfold a; positivity
    obtain ⟨C, hC⟩ := curve_estimate H x hx hgen z (fun _ ↦ one_ne_zero) ha
      (by
        have lt : (deg (lineDiv qbar x) : ℝ) < a := (le_abs_self _).trans_lt (lt_add_one _)
        refine lt.trans_le (le_mul_of_one_le_right ha.le ?_)
        have gg : 2 ≤ (genus qbar F : ℝ) := by exact_mod_cast g
        linarith [(Nat.cast_nonneg (marks qbar z).ncard : (0 : ℝ) ≤ _)])
      hu
    refine ⟨C, ?_⟩
    intro P E _ hEx
    have hm : ∀ i, P.res (z i) ∈ E := by simp [z]
    specialize hC P E hEx hm
    have r : rad E (P.res ∘ z) = 0 := by
      simp [Function.comp_def, rad_eq hm, radical]
    rw [r, mul_zero, zero_add] at hC
    exact hC.trans (le_add_of_nonneg_left (mul_nonneg hc.le (rad_nonneg _ _)))
  · obtain ⟨C, hC⟩ := curve_estimate H x hx hgen x hx hc d hu
    exact ⟨C, fun P E _ hm ↦ hC P E hm hm⟩

end AbcDConjecture.Vojta.Unbounded.Four
