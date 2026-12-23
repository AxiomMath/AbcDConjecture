/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Gauge.NF
public import AbcDConjecture.Vojta.Unbounded.FieldTerms
public import Mathlib.Order.Filter.Ultrafilter.Defs
import AbcDConjecture.Transcendence.Exponential.RR.SpanCost
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.Linarith.Frontend

/-!
# Absorbing field losses at any positive rate
-/

@[expose] public section

open AbcDConjecture.Transcendence.Arith
open AbcDConjecture.Transcendence.Exponential.RR.K
open Filter Module NumberField Real

namespace AbcDConjecture.Vojta.Unbounded

/-- Some positive rate at each index makes the field cost eventually absorbable by `H`,
even after multiplication by any function of the rate. -/
def NegligibleFieldCost {ι : Type} (u : Ultrafilter ι) (H : ι → ℝ) (F : ι → Type)
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] : Prop :=
  ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧
    ∀ C : ℝ → ℝ, ∀ᶠ i in u, C (r i) * cost (r i) (F i) ≤ H i

/-- At every positive rate, the field loss is bounded by a multiple of the field cost. -/
theorem fieldLoss_le_cost (F : Type) [Field F] [NumberField F]
    {r : ℝ} (hr : 0 < r) :
    Gauge.fieldLoss F ≤ (164 + r⁻¹) * cost r F := by
  apply (SpanCost.fieldLoss_le F).trans
  rw [cost]
  have h := log_nonneg (SpanCost.root_one_le F)
  have d : 1 ≤ (finrank ℚ F : ℝ) := by exact_mod_cast finrank_pos
  have p := one_le_rpow d hr.le
  have ri := inv_nonneg.mpr hr.le
  have dp := log_natCast_le_rpow_div (finrank ℚ F) hr
  rw [div_eq_mul_inv] at dp
  nlinarith [mul_nonneg ri (mul_nonneg (zero_le_one.trans p) h)]

/-- If the field cost is negligible, the field loss is eventually at most `ε` times `H`
for every positive `ε`. -/
theorem NegligibleFieldCost.fieldLoss {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ}
    {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (hc : NegligibleFieldCost u H F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in u, Gauge.fieldLoss (F i) ≤ ε * H i := by
  obtain ⟨r, hr, h⟩ := hc
  refine (h (fun r => (164 + r⁻¹) / ε)).mono fun i hi => (fieldLoss_le_cost (F i) (hr i)).trans ?_
  rw [← div_le_iff₀' hε, mul_div_right_comm]
  exact hi

end AbcDConjecture.Vojta.Unbounded
