/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
/-
Assembled by AxiomProver.
-/
/- Ported with adaptations from ProjectVD, VD/LLD/LogDerivLemma.lean,
   commit 5606b50ee6348c502410a0526be26e0dac7a1bc2. -/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.MeasureTheory.Measure.Filter
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.MeasureTheory.Function.BorelGrowth
import AbcDConjecture.Green.LLD.LogDerivTwoRadius

/-!
# The lemma on the logarithmic derivative

Nevanlinna’s logarithmic derivative lemma bounds `m(r, f′/f)` by `O(log⁺ T(r, f) + log r)` outside
a set of finite Lebesgue measure. The proof combines the two-radius estimate with Borel’s growth
lemma.
-/

public section

open Asymptotics Filter MeasureTheory Real Set ValueDistribution

/-!
## The Lemma on the Logarithmic Derivative
-/

/-- **Nevanlinna's Lemma on the Logarithmic Derivative**: for a meromorphic function `f` on the
complex plane, the proximity function of `logDeriv f = f'/f` for the value `⊤` satisfies
`m(r, f'/f) = O(log⁺ T(r, f) + log r)` as `r → ∞`, outside an exceptional set of finite
Lebesgue measure. -/
theorem ValueDistribution.isBigO_proximity_logDeriv {f : ℂ → ℂ} (hf : Meromorphic f) :
    proximity (logDeriv f) ⊤ =O[volume.cofinite ⊓ atTop]
      fun r ↦ log⁺ (characteristic f ⊤ r) + Real.log r := by
  obtain ⟨c, hc₁, hc⟩ := AbcDConjecture.Green.LLD.exists_proximity_logDeriv_le hf
  -- The comparison function `S`, monotone and `≥ 1`
  set S : ℝ → ℝ := fun r ↦ max 1 (characteristic f ⊤ r) with hS_def
  have hS1 : ∀ r, 1 ≤ S r := fun r ↦ le_max_left _ _
  have hSpos : ∀ r, 0 < S r := fun r ↦ lt_of_lt_of_le one_pos (hS1 r)
  have hSmono : MonotoneOn S (Ici 1) := fun x hx y hy hxy ↦
    max_le_max le_rfl (characteristic_monotoneOn hf (mem_Ioi.2 (lt_of_lt_of_le one_pos hx))
      (mem_Ioi.2 (lt_of_lt_of_le one_pos hy)) hxy)
  -- Borel's growth lemma (T2)
  have hBorel := hSmono.eventually_le_two_mul (hSpos 1).le
  rw [isBigO_iff]
  refine ⟨c * (3 + 2 * Real.log 2), ?_⟩
  filter_upwards [hBorel, mem_inf_of_right (eventually_ge_atTop (Real.exp 1))] with r hBor hre
  have hexp1 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hr1 : (1:ℝ) ≤ r := by linarith
  have hlogr : 1 ≤ Real.log r := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hre
  have hT₀r : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
  -- Apply the two-radius estimate (T1) with `R := r + (S r)⁻¹`
  have hrR : r < r + (S r)⁻¹ := lt_add_of_pos_right _ (inv_pos.2 (hSpos r))
  have hRle : r + (S r)⁻¹ ≤ 2 * r := by
    have h₁ : (S r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hS1 r)
    linarith
  have h₁ := hc r (r + (S r)⁻¹) hr1 hrR
  have hT₀R : 0 ≤ characteristic f ⊤ (r + (S r)⁻¹) := characteristic_nonneg (by linarith)
  -- The error term equals `log⁺` of the characteristic
  have eS : log⁺ (S r) = log⁺ (characteristic f ⊤ r) := by
    calc log⁺ (S r)
        = Real.log (S r) := posLog_eq_log (by rw [abs_of_pos (hSpos r)]; exact hS1 r)
      _ = log⁺ (characteristic f ⊤ r) := (posLog_eq_log_max_one hT₀r).symm
  have e₁ : log⁺ (r + (S r)⁻¹ - r)⁻¹ = log⁺ (characteristic f ⊤ r) := by
    rw [add_sub_cancel_left, inv_inv, eS]
  -- The radius term
  have e₂ : Real.log (r + (S r)⁻¹) ≤ Real.log 2 + Real.log r := by
    calc Real.log (r + (S r)⁻¹)
        ≤ Real.log (2 * r) := Real.log_le_log (by linarith) hRle
      _ = Real.log 2 + Real.log r := Real.log_mul two_ne_zero (by linarith)
  -- The characteristic at the enlarged radius, controlled by Borel's lemma
  have e₃ : log⁺ (characteristic f ⊤ (r + (S r)⁻¹))
      ≤ Real.log 2 + log⁺ (characteristic f ⊤ r) := by
    have h₂ : characteristic f ⊤ (r + (S r)⁻¹) ≤ 2 * S r :=
      le_trans (le_max_right _ _) hBor
    calc log⁺ (characteristic f ⊤ (r + (S r)⁻¹))
        ≤ log⁺ (2 * S r) := posLog_le_posLog (neg_one_lt_zero.le.trans hT₀R) h₂
      _ ≤ log⁺ 2 + log⁺ (S r) := posLog_mul
      _ ≤ Real.log 2 + log⁺ (characteristic f ⊤ r) := by
          rw [posLog_eq_log (by norm_num), eS]
  -- Assemble
  rw [Real.norm_eq_abs, abs_of_nonneg (proximity_nonneg r), Real.norm_eq_abs,
    abs_of_nonneg (by linarith [posLog_nonneg (x := characteristic f ⊤ r)])]
  have hlog2 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hbr : log⁺ (characteristic f ⊤ (r + (S r)⁻¹)) + Real.log (r + (S r)⁻¹)
        + log⁺ (r + (S r)⁻¹ - r)⁻¹ + 1
      ≤ (3 + 2 * Real.log 2) * (log⁺ (characteristic f ⊤ r) + Real.log r) := by
    rw [e₁]
    nlinarith [e₂, e₃, posLog_nonneg (x := characteristic f ⊤ r),
      mul_nonneg hlog2 (posLog_nonneg (x := characteristic f ⊤ r)),
      mul_nonneg hlog2 (by linarith : (0:ℝ) ≤ Real.log r - 1)]
  calc proximity (logDeriv f) ⊤ r
      ≤ c * (log⁺ (characteristic f ⊤ (r + (S r)⁻¹)) + Real.log (r + (S r)⁻¹)
          + log⁺ (r + (S r)⁻¹ - r)⁻¹ + 1) := h₁
    _ ≤ c * ((3 + 2 * Real.log 2) * (log⁺ (characteristic f ⊤ r) + Real.log r)) :=
        mul_le_mul_of_nonneg_left hbr hc₁
    _ = c * (3 + 2 * Real.log 2) * (log⁺ (characteristic f ⊤ r) + Real.log r) :=
        (mul_assoc _ _ _).symm
