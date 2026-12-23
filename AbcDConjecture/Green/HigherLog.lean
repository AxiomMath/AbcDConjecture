/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
public import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import AbcDConjecture.Green.LLD.LogDerivLemma
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Algebra.Order.WithTop.Untop0
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Topology.DiscreteSubset

/-!
# Higher logarithmic derivatives

The scalar logarithmic derivative estimate controls all ratios of iterated derivatives
by the original meromorphic function. We use raw complex-valued functions throughout:
identities involving cancellation hold on the codiscrete filter, which suffices for
proximity at nonzero radii.
-/

open Asymptotics Filter MeasureTheory Real Set ValueDistribution
open scoped Function Topology

namespace AbcDConjecture.Green

/-- The error function in the logarithmic derivative estimates. -/
@[expose] public noncomputable def logDerivativeError (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  log⁺ (characteristic f ⊤ r) + log r

variable (scalarLLD : ∀ {f : ℂ → ℂ}, Meromorphic f →
    proximity (logDeriv f) ⊤ =O[(volume : Measure ℝ).cofinite ⊓ atTop] logDerivativeError f)

private lemma bigO_of_eventually_nonneg_le {l : Filter ℝ} {u v : ℝ → ℝ}
    (hu : ∀ᶠ r in l, 0 ≤ u r) (huv : ∀ᶠ r in l, u r ≤ v r) : u =O[l] v := by
  apply (IsBigOWith.of_bound (c := 1) ?_).isBigO
  filter_upwards [hu, huv] with r hr hrv
  rw [Real.norm_of_nonneg hr, Real.norm_of_nonneg (hr.trans hrv), one_mul]
  exact hrv

private lemma eventually_one_le_log {l : Filter ℝ} (hl : l ≤ atTop) :
    ∀ᶠ r in l, 1 ≤ log r := by
  filter_upwards [(eventually_ge_atTop (exp 1)).filter_mono hl] with r hr
  simpa only [log_exp] using log_le_log (exp_pos 1) hr

private lemma eventually_proximity_zero {g : ℂ → ℂ} (hg : g =ᶠ[codiscrete ℂ] 0) :
    proximity g ⊤ =ᶠ[atTop] 0 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  rw [proximity_congr_codiscrete hg (ne_of_gt (zero_lt_one.trans_le hr))]
  change proximity (fun _ : ℂ ↦ (0 : ℂ)) ⊤ r = 0
  simp

private lemma meromorphic_iteratedDeriv {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ) :
    Meromorphic (iteratedDeriv k f) := by
  rw [iteratedDeriv_eq_iterate]
  exact hf.iterated_deriv

private lemma iteratedDeriv_eventually_zero {f : ℂ → ℂ} (hf : f =ᶠ[codiscrete ℂ] 0) (k : ℕ) :
    iteratedDeriv k f =ᶠ[codiscrete ℂ] 0 := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih => simpa only [iteratedDeriv_succ, deriv_zero] using ih.codiscrete_deriv

private lemma eventually_ne_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hn : ∀ z, meromorphicOrderAt f z ≠ ⊤) : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 := by
  exact hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero (fun z _ ↦ hn z)

/-- Differentiation at most doubles the logarithmic pole count at each radius `r ≥ 1`. -/
public theorem logCounting_deriv_top_le {f : ℂ → ℂ} (hf : Meromorphic f) {r : ℝ} (hr : 1 ≤ r) :
    logCounting (deriv f) ⊤ r ≤ 2 * logCounting f ⊤ r := by
  let D := (MeromorphicOn.divisor f univ)⁻
  have hD : (MeromorphicOn.divisor (deriv f) univ)⁻ ≤ D + D := by
    intro z
    change (MeromorphicOn.divisor (deriv f) univ z)⁻ ≤
      (MeromorphicOn.divisor f univ z)⁻ + (MeromorphicOn.divisor f univ z)⁻
    rw [hf.deriv.meromorphicOn.divisor_apply (mem_univ z),
      hf.meromorphicOn.divisor_apply (mem_univ z)]
    by_cases hz : 0 ≤ meromorphicOrderAt f z
    · obtain ⟨g, hg, he⟩ := (hf z).meromorphicOrderAt_nonneg_iff.mp hz
      have h : 0 ≤ (meromorphicOrderAt (deriv f) z).untop₀ := by
        rw [meromorphicOrderAt_congr he.nhdsNE_deriv]
        exact WithTop.untop₀_nonneg.mpr (hg.deriv.meromorphicAt.meromorphicOrderAt_nonneg_iff.mpr
          ⟨deriv g, hg.deriv, EventuallyEq.rfl⟩)
      simp [negPart_eq_zero.mpr h, negPart_nonneg]
    · have hneg := lt_of_not_ge hz
      have htop : meromorphicOrderAt f z ≠ ⊤ := ne_top_of_lt hneg
      let n := (meromorphicOrderAt f z).untop₀
      have hn : (n : WithTop ℤ) = meromorphicOrderAt f z := WithTop.coe_untop₀_of_ne_top htop
      have hnneg : n < 0 := by exact_mod_cast hn ▸ hneg
      have hdn : meromorphicOrderAt (deriv f) z = (↑(n - 1) : WithTop ℤ) :=
        meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hnneg.ne) hn.symm
      rw [← hn, hdn, WithTop.untop₀_coe, WithTop.untop₀_coe,
        negPart_eq_neg.mpr (by omega : n - 1 ≤ 0), negPart_eq_neg.mpr hnneg.le]
      omega
  rw [logCounting_top, logCounting_top]
  calc
    _ ≤ (D + D).logCounting r := Function.locallyFinsuppWithin.logCounting_le hD hr
    _ = 2 * D.logCounting r := by rw [map_add, Pi.add_apply, two_mul]

private lemma proximity_deriv_top_eventuallyLE {f : ℂ → ℂ} (hf : Meromorphic f) :
    proximity (deriv f) ⊤ ≤ᶠ[atTop] proximity f ⊤ + proximity (logDeriv f) ⊤ := by
  have he : deriv f =ᶠ[codiscrete ℂ] f * logDeriv f := by
    by_cases hn : ∀ z, meromorphicOrderAt f z ≠ ⊤
    · filter_upwards [eventually_ne_zero hf hn] with z hz
      change deriv f z = f z * (deriv f z / f z)
      rw [mul_comm, div_mul_cancel₀ _ hz]
    · push Not at hn
      have hzero := hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp hn
      filter_upwards [hzero, hzero.codiscrete_deriv] with z hz hdz
      change f z = 0 at hz
      change deriv f z = deriv (0 : ℂ → ℂ) z at hdz
      simp [hz, hdz]
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  rw [proximity_congr_codiscrete he (ne_of_gt (zero_lt_one.trans_le hr))]
  exact proximity_mul_top_le hf hf.logDeriv r

include scalarLLD in
/-- The characteristic of the first derivative is bounded by that of the original function
plus `log r`, on the same filter as the scalar logarithmic derivative estimate. -/
public theorem isBigO_characteristic_deriv {f : ℂ → ℂ} (hf : Meromorphic f) :
    characteristic (deriv f) ⊤ =O[(volume : Measure ℝ).cofinite ⊓ atTop]
      (fun r ↦ characteristic f ⊤ r + log r) := by
  obtain ⟨C, hC, hCbound⟩ := (scalarLLD hf).exists_nonneg
  apply (IsBigOWith.of_bound (c := 2 + C) ?_).isBigO
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono inf_le_right,
    (proximity_deriv_top_eventuallyLE hf).filter_mono inf_le_right, hCbound.bound]
    with r hr hm hbound
  have hf₀ : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr
  have hlog : 0 ≤ log r := log_nonneg hr
  rw [Real.norm_of_nonneg (characteristic_nonneg hr), Real.norm_of_nonneg (add_nonneg hf₀ hlog)]
  rw [logDerivativeError, Real.norm_of_nonneg (proximity_nonneg _),
    Real.norm_of_nonneg (add_nonneg posLog_nonneg hlog)] at hbound
  have hpos : log⁺ (characteristic f ⊤ r) ≤ characteristic f ⊤ r := by
    simpa only [abs_of_nonneg hf₀] using posLog_le_abs (characteristic f ⊤ r)
  have htwo : 0 ≤ proximity f ⊤ r + 2 * log r :=
    add_nonneg (proximity_nonneg r) (mul_nonneg (by norm_num) hlog)
  have hcount := logCounting_deriv_top_le hf hr
  have herr : proximity (logDeriv f) ⊤ r ≤ C * (characteristic f ⊤ r + log r) :=
    hbound.trans (mul_le_mul_of_nonneg_left (add_le_add hpos le_rfl) hC)
  simp only [characteristic, Pi.add_apply] at herr hm ⊢
  linarith only [hm, herr, htwo, hcount]

private lemma isBigO_logDerivativeError_of_characteristic {f g : ℂ → ℂ}
    (h : characteristic g ⊤ =O[(volume : Measure ℝ).cofinite ⊓ atTop]
      (fun r ↦ characteristic f ⊤ r + log r)) :
    logDerivativeError g =O[(volume : Measure ℝ).cofinite ⊓ atTop] logDerivativeError f := by
  obtain ⟨C, _, hCbound⟩ := h.exists_nonneg
  apply (IsBigOWith.of_bound (c := log⁺ C + log 2 + 2) ?_).isBigO
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono inf_le_right,
    eventually_one_le_log (l := (volume : Measure ℝ).cofinite ⊓ atTop) inf_le_right, hCbound.bound]
    with r hr hrlog hbound
  have hlog : 0 ≤ log r := zero_le_one.trans hrlog
  have hf₀ : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr
  rw [Real.norm_of_nonneg (characteristic_nonneg hr),
    Real.norm_of_nonneg (add_nonneg hf₀ hlog)] at hbound
  simp only [logDerivativeError, Real.norm_of_nonneg (add_nonneg posLog_nonneg hlog)]
  have h₁ := posLog_le_posLog (show -1 ≤ characteristic g ⊤ r by
    exact neg_one_lt_zero.le.trans (characteristic_nonneg hr)) hbound
  have h₂ := posLog_mul (x := C) (y := characteristic f ⊤ r + log r)
  have h₃ := posLog_add (x := characteristic f ⊤ r) (y := log r)
  have h₄ : log⁺ (log r) ≤ log r := by simpa only [abs_of_nonneg hlog] using posLog_le_abs (log r)
  have h₅ : 0 ≤ log⁺ (characteristic f ⊤ r) := posLog_nonneg
  have h₆ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h₇ : 0 ≤ log⁺ C := posLog_nonneg
  nlinarith

include scalarLLD in
/-- The proximity of `f⁽ᵏ⁾ / f` has the same error term as the scalar logarithmic derivative.
This includes meromorphic functions with a zero germ, and derivatives that vanish identically
as meromorphic functions. -/
public theorem isBigO_proximity_iteratedDeriv_div {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ) :
    proximity (iteratedDeriv k f / f) ⊤ =O[(volume : Measure ℝ).cofinite ⊓ atTop]
      logDerivativeError f := by
  induction k generalizing f with
  | zero =>
    have h : proximity (iteratedDeriv 0 f / f) ⊤ = 0 := by
      rw [iteratedDeriv_zero, proximity_top]
      have hlog : (fun z ↦ log⁺ ‖(f / f) z‖) = fun _ ↦ 0 := by
        funext z
        by_cases hz : f z = 0 <;> simp [hz, div_self]
      rw [hlog]
      ext r
      exact circleAverage_const 0 0 r
    rw [h]
    exact isBigO_zero _ _
  | succ k ih =>
    rw [iteratedDeriv_succ']
    by_cases hdn : ∀ z, meromorphicOrderAt (deriv f) z ≠ ⊤
    · have he : iteratedDeriv k (deriv f) / f =ᶠ[codiscrete ℂ]
          (iteratedDeriv k (deriv f) / deriv f) * logDeriv f := by
        filter_upwards [eventually_ne_zero hf.deriv hdn] with z hz
        change iteratedDeriv k (deriv f) z / f z =
          iteratedDeriv k (deriv f) z / deriv f z * (deriv f z / f z)
        rw [← mul_div_assoc, div_mul_cancel₀ _ hz]
      have hprod := proximity_mul_top_le ((meromorphic_iteratedDeriv hf.deriv k).div hf.deriv)
        hf.logDeriv
      have hle : ∀ᶠ r in (volume : Measure ℝ).cofinite ⊓ atTop,
          proximity (iteratedDeriv k (deriv f) / f) ⊤ r ≤
            proximity (iteratedDeriv k (deriv f) / deriv f) ⊤ r + proximity (logDeriv f) ⊤ r := by
        filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono inf_le_right] with r hr
        rw [proximity_congr_codiscrete he (ne_of_gt (zero_lt_one.trans_le hr))]
        exact hprod r
      have hi := (ih hf.deriv).trans
        (isBigO_logDerivativeError_of_characteristic (isBigO_characteristic_deriv scalarLLD hf))
      exact (bigO_of_eventually_nonneg_le (Eventually.of_forall proximity_nonneg) hle).trans
        (hi.add (scalarLLD hf))
    · -- A raw representative of the zero germ need only vanish off a discrete set.
      push Not at hdn
      have hzero := hf.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp hdn
      have he : iteratedDeriv k (deriv f) / f =ᶠ[codiscrete ℂ] 0 := by
        filter_upwards [iteratedDeriv_eventually_zero hzero k] with z hz
        change iteratedDeriv k (deriv f) z = 0 at hz
        simp [hz]
      exact (isBigO_zero _ _).congr'
        ((eventually_proximity_zero he).filter_mono inf_le_right).symm EventuallyEq.rfl

/-- The higher logarithmic derivative estimate outside a set of finite Lebesgue measure. -/
public theorem isBigO_proximity_higherLogDeriv {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ) :
    proximity (iteratedDeriv k f / f) ⊤ =O[(volume : Measure ℝ).cofinite ⊓ atTop]
      (fun r ↦ log⁺ (characteristic f ⊤ r) + log r) :=
  isBigO_proximity_iteratedDeriv_div (fun hg ↦ ValueDistribution.isBigO_proximity_logDeriv hg)
    hf k

end AbcDConjecture.Green
