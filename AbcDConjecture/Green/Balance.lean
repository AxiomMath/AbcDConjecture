/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.LocallyFinsupp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The final height contradiction in Green's argument

An inequality of divisors bounds the logarithmic count by a strict fraction of the height,
up to a constant. The proximity errors are little-o of the height, so the height cannot be
bounded above by the count plus those errors.
-/

namespace AbcDConjecture.Green

open Asymptotics Filter Function.locallyFinsuppWithin MeasureTheory Real Set
open scoped BigOperators ENNReal

/-- A set of finite Lebesgue measure cannot contain any right ray. -/
public theorem volumeCofinite_inf_atTop_neBot :
    ((volume : Measure ℝ).cofinite ⊓ atTop).NeBot := by
  constructor
  intro h
  obtain ⟨U, hU, V, hV, hUV⟩ := inf_eq_bot_iff.mp h
  obtain ⟨a, ha⟩ := eventually_atTop.mp (show ∀ᶠ r in atTop, r ∈ V from hV)
  have hsub : Ici a ⊆ Uᶜ := by
    intro r hr hrU
    have hmem : r ∈ U ∩ V := ⟨hrU, ha r hr⟩
    simp [hUV] at hmem
  have hle : ∞ ≤ volume Uᶜ := by
    rw [← Real.volume_Ici (a := a)]
    exact measure_mono hsub
  exact (not_lt_of_ge hle) (Measure.mem_cofinite.mp hU)

/-- A positive height cannot be bounded by a strict fraction of itself plus a little-o error. -/
public theorem false_of_height_le_mul_add_isLittleO {α : Type*} {l : Filter α} [l.NeBot]
    {H E : α → ℝ} {a : ℝ} (ha : a < 1) (hpos : ∀ᶠ r in l, 0 < H r) (hE : E =o[l] H)
    (hH : ∀ᶠ r in l, H r ≤ a * H r + E r) : False := by
  have hε : 0 < (1 - a) / 2 := by linarith
  obtain ⟨r, hr, hEr, hHr⟩ := (hpos.and ((hE.bound hε).and hH)).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr] at hEr
  have halt : a + (1 - a) / 2 < 1 := by linarith
  apply (not_lt_of_ge hHr)
  calc
    a * H r + E r ≤ a * H r + ((1 - a) / 2) * H r :=
      add_le_add_right ((le_abs_self _).trans hEr) _
    _ = (a + (1 - a) / 2) * H r := (add_mul ..).symm
    _ < 1 * H r := mul_lt_mul_of_pos_right halt hr
    _ = H r := one_mul _

private theorem log_isLittleO_height {H : ℝ → ℝ}
    (hGrowth : ∀ c : ℝ, ∀ᶠ r in atTop, c * Real.log r ≤ H r) :
    Real.log =o[atTop] H := by
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 0, hGrowth c⁻¹] with r hlog hg
  have hH : 0 ≤ H r := (mul_nonneg (inv_nonneg.mpr hc.le) hlog).trans hg
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg hH]
  calc
    Real.log r = c * (c⁻¹ * Real.log r) := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    _ ≤ c * H r := mul_le_mul_of_nonneg_left hg hc.le

/-- The divisor inequality and the proximity bounds contradict superlogarithmic height growth.
The real-valued errors `E i` can be the proximity functions of any meromorphic ratios. -/
public theorem false_of_logCounting_balance {q m d : ℕ} (hgap : q * (m - 1) < d)
    {H : ℝ → ℝ} {E : Fin q → ℝ → ℝ}
    {A : Fin q → Function.locallyFinsupp ℂ ℤ} {B : Function.locallyFinsupp ℂ ℤ}
    {C₀ : ℝ} {C : Fin q → ℝ}
    (hH : ∀ᶠ r in volume.cofinite ⊓ atTop,
      H r ≤ (∑ i, E i r) + B.logCounting r + C₀)
    (hdiv : d • B ≤ (m - 1) • ∑ i, A i)
    (hA : ∀ i, ∀ᶠ r in volume.cofinite ⊓ atTop, (A i).logCounting r ≤ H r + C i)
    (hE : ∀ i, E i =O[volume.cofinite ⊓ atTop] fun r => log⁺ (H r) + Real.log r)
    (hGrowth : ∀ c : ℝ, ∀ᶠ r in atTop, c * Real.log r ≤ H r) : False := by
  let F := (volume : Measure ℝ).cofinite ⊓ atTop
  let _ : F.NeBot := volumeCofinite_inf_atTop_neBot
  have hF : F ≤ atTop := inf_le_right
  have hHeight : Tendsto H atTop atTop := tendsto_atTop.mpr fun c => by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop c, hGrowth 1] with r hc hr
    exact hc.trans (by simpa only [one_mul] using hr)
  have hposLog : (fun r => log⁺ (H r)) =o[atTop] H := by
    have hcomp : (fun r => Real.log (H r)) =o[atTop] H :=
      Real.isLittleO_log_id_atTop.comp_tendsto hHeight
    refine hcomp.congr' ?_ EventuallyEq.rfl
    filter_upwards [hHeight.eventually_ge_atTop 1] with r hr
    exact (Real.posLog_eq_log (hr.trans (le_abs_self _))).symm
  have hlog : (fun r => log⁺ (H r) + Real.log r) =o[F] H :=
    (hposLog.add (log_isLittleO_height hGrowth)).mono hF
  have hEsum : (fun r => ∑ i, E i r) =o[F] H :=
    IsLittleO.fun_sum fun i _ => (hE i).trans_isLittleO hlog
  let k : ℝ := ((m - 1 : ℕ) : ℝ) / d
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hgap)
  have hk : k * (q : ℝ) < 1 := by
    dsimp [k]
    rw [div_mul_eq_mul_div, mul_comm, div_lt_iff₀ hd, one_mul, ← Nat.cast_mul]
    exact Nat.cast_lt.mpr hgap
  have hAll : ∀ᶠ r in F, ∀ i, (A i).logCounting r ≤ H r + C i := eventually_all.mpr hA
  have hcount : ∀ᶠ r in F, B.logCounting r ≤ k * ((q : ℝ) * H r + ∑ i, C i) := by
    filter_upwards [(logCounting_eventuallyLE hdiv).filter_mono hF, hAll] with r hr hAr
    have hmono : (d : ℝ) * B.logCounting r ≤ ((m - 1 : ℕ) : ℝ) * ∑ i, (A i).logCounting r := by
      simpa only [map_nsmul, map_sum, Pi.smul_apply, Finset.sum_apply, nsmul_eq_mul] using hr
    have hsum : (∑ i, (A i).logCounting r) ≤ (q : ℝ) * H r + ∑ i, C i := by
      simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hAr i)
    dsimp [k]
    rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm (B.logCounting r)]
    exact hmono.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  let K : ℝ := k * (∑ i, C i) + C₀
  have hK : (fun _ : ℝ => K) =o[F] H :=
    ((isLittleO_const_id_atTop K).comp_tendsto hHeight).mono hF
  refine false_of_height_le_mul_add_isLittleO hk
    ((hHeight.eventually_gt_atTop 0).filter_mono hF) (hEsum.add hK) ?_
  filter_upwards [hH, hcount] with r hr hBr
  calc
    H r ≤ (∑ i, E i r) + B.logCounting r + C₀ := hr
    _ ≤ (∑ i, E i r) + k * ((q : ℝ) * H r + ∑ i, C i) + C₀ :=
      add_le_add_left (add_le_add_right hBr _) _
    _ = _ := by dsimp [K]; ring

end AbcDConjecture.Green
