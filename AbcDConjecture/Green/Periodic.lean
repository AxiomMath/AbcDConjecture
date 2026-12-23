/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Algebra.Order.WithTop.Untop0
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Filter.Map
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.LocallyFinsupp
import Mathlib.Topology.NhdsWithin

/-!
# Exponential pullback and growth of periodic meromorphic functions

A value attained at a point of analyticity of a nonconstant periodic meromorphic function is
also attained at every translate by the period. Counting arbitrarily many of these zeros and
applying the first main theorem gives eventual lower bounds for the characteristic by any
multiple of `log`.
-/

namespace AbcDConjecture.Green

open Filter Function Set ValueDistribution
open scoped Topology

/-- Pullback by `exp` takes a meromorphic function on the punctured plane to a meromorphic
function on the whole plane. -/
public theorem meromorphic_comp_exp_of_meromorphicOn {f : ℂ → ℂ}
    (hf : MeromorphicOn f ({0}ᶜ : Set ℂ)) : Meromorphic (f ∘ Complex.exp) :=
  fun z => (hf _ (mem_compl_singleton_iff.mpr (Complex.exp_ne_zero z))).comp_analyticAt
    analyticAt_cexp

/-- Pullback by `exp` preserves meromorphicity on the plane. -/
public theorem meromorphic_comp_exp {f : ℂ → ℂ} (hf : Meromorphic f) :
    Meromorphic (f ∘ Complex.exp) :=
  meromorphic_comp_exp_of_meromorphicOn hf.meromorphicOn

/-- Every function pulled back by `exp` has period `2πi`. -/
public theorem periodic_comp_exp {α : Type*} (f : ℂ → α) :
    Periodic (f ∘ Complex.exp) (2 * (Real.pi : ℂ) * Complex.I) :=
  fun z => congrArg f (Complex.exp_periodic z)

/-- Exponential pullback preserves and reflects equality of punctured germs. -/
public theorem eventuallyEq_comp_exp_nhdsNE_iff {α : Type*} {f g : ℂ → α} {z : ℂ} :
    f ∘ Complex.exp =ᶠ[𝓝[≠] z] g ∘ Complex.exp ↔ f =ᶠ[𝓝[≠] (Complex.exp z)] g := by
  constructor
  · intro h
    have hs := eventually_nhdsWithin_iff.mp h
    apply eventually_nhdsWithin_iff.mpr
    rw [← (Complex.hasStrictDerivAt_exp z).map_nhds_eq (Complex.exp_ne_zero z)]
    refine eventually_map.mpr (hs.mono fun w hw hne => hw ?_)
    exact mem_compl_singleton_iff.mpr (fun h => hne (congrArg Complex.exp h))
  · intro h
    exact h.comp_tendsto ((Complex.hasDerivAt_exp z).tendsto_nhdsNE (Complex.exp_ne_zero z))

/-- On globally meromorphic functions, exponential pullback is injective modulo codiscrete
agreement. Agreement near `1` suffices for the converse by the identity theorem. -/
public theorem eventuallyEq_comp_exp_codiscrete_iff {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hg : Meromorphic g) :
    f ∘ Complex.exp =ᶠ[codiscrete ℂ] g ∘ Complex.exp ↔ f =ᶠ[codiscrete ℂ] g := by
  rw [eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE]
  constructor
  · intro h
    have he := eventuallyEq_comp_exp_nhdsNE_iff.mp (h 0)
    have hord : meromorphicOrderAt (f - g) (Complex.exp 0) = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr (he.mono fun _ hfg => sub_eq_zero.mpr hfg)
    have hzero := (hf.sub hg).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp
      ⟨_, hord⟩
    exact hzero.mono fun _ hfg => sub_eq_zero.mp hfg
  · intro h z
    exact eventuallyEq_comp_exp_nhdsNE_iff.mpr (h.filter_mono (nhdsNE_le_codiscrete _))

open Function.locallyFinsuppWithin in
private theorem eventually_mul_log_add_le_logCounting {D : locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D) (hInf : D.support.Infinite) (C B : ℝ) :
    ∀ᶠ r in atTop, C * Real.log r + B ≤ D.logCounting r := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt C
  obtain ⟨s, hs, hcard⟩ := hInf.exists_subset_card_eq N
  let A : locallyFinsupp ℂ ℤ := ∑ z ∈ s, single z 1
  have hle : A ≤ D := by
    rw [Function.locallyFinsuppWithin.le_def, Pi.le_def]
    intro w
    simp only [A, coe_sum, Finset.sum_apply, single_apply, Finset.sum_ite_eq]
    have hw₀ : 0 ≤ D w := by simpa using Function.locallyFinsuppWithin.le_def.mp hD w
    by_cases hw : w ∈ s
    · have hne : D w ≠ 0 := mem_support.mp (hs hw)
      simpa [hw] using (show 1 ≤ D w by omega)
    · simpa [hw] using hw₀
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z ∈ s, ‖z‖ ≤ R := s.finite_toSet.isBounded.exists_norm_le
  let K := ∑ z ∈ s, Real.log ‖z‖
  have hlog : Tendsto (fun r => ((N : ℝ) - C) * Real.log r) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (sub_pos.mpr hN)
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop (1 : ℝ),
    hlog.eventually_ge_atTop (K + B)] with r hr h1 hlarge
  have hA : A.logCounting r = (N : ℝ) * Real.log r - K := calc
    A.logCounting r = ∑ z ∈ s, logCounting (single z 1) r := by simp [A]
    _ = ∑ z ∈ s, (Real.log r - Real.log ‖z‖) := by
      apply Finset.sum_congr rfl
      intro z hz
      simpa using logCounting_single_eq_log_sub_const (n := 1) ((hR z hz).trans hr)
    _ = (N : ℝ) * Real.log r - K := by simp [Finset.sum_sub_distrib, K, hcard]
  calc
    C * Real.log r + B ≤ A.logCounting r := by rw [hA]; linarith
    _ ≤ D.logCounting r := logCounting_le hle h1

/-- The characteristic of a meromorphic function with a nonzero period, nonconstant modulo
codiscrete agreement, eventually dominates every prescribed multiple of `log`. -/
public theorem eventually_mul_log_le_characteristic_of_periodic {p : ℂ → ℂ} {τ : ℂ}
    (hp : Meromorphic p) (hper : Periodic p τ) (hτ : τ ≠ 0)
    (hnc : ∀ a : ℂ, ¬ p =ᶠ[codiscrete ℂ] (fun _ => a)) (C : ℝ) :
    ∀ᶠ r in atTop, C * Real.log r ≤ characteristic p ⊤ r := by
  obtain ⟨z, hz⟩ := (hp (0 : ℂ)).eventually_analyticAt.exists
  let q : ℂ → ℂ := fun w => p w - p z
  have hq : Meromorphic q := hp.sub (Meromorphic.const (p z))
  have hzq : AnalyticAt ℂ q z := hz.sub analyticAt_const
  have hpos : 0 < meromorphicOrderAt q z :=
    (tendsto_zero_iff_meromorphicOrderAt_pos (hq z)).mp (by
      simpa [q] using hzq.continuousAt.continuousWithinAt.tendsto)
  have hfinite : meromorphicOrderAt q z ≠ ⊤ := by
    intro htop
    have hzero := hq.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩
    exact hnc (p z) (hzero.mono fun _ hw => sub_eq_zero.mp hw)
  let D := (MeromorphicOn.divisor q univ)⁺
  have hInf : D.support.Infinite := by
    let w (n : ℕ) := z + n • τ
    apply Set.infinite_of_injective_forall_mem (f := w)
    · intro m n hmn
      have hmul : (m : ℂ) * τ = (n : ℂ) * τ := by
        simpa only [w, add_right_inj, nsmul_eq_mul] using hmn
      exact Nat.cast_injective (mul_right_cancel₀ hτ hmul)
    · intro n
      have heq : (fun u => q (u + n • τ)) = q :=
        funext fun u => congrArg (fun a => a - p z) ((hper.nsmul n) u)
      have ho : meromorphicOrderAt q (w n) = meromorphicOrderAt q z := by
        change meromorphicOrderAt q (z + n • τ) = meromorphicOrderAt q z
        rw [← meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt, heq]
      have hd : 0 ≤ (meromorphicOrderAt q z).untop₀ := WithTop.untop₀_nonneg.mpr hpos.le
      have hne : (meromorphicOrderAt q z).untop₀ ≠ 0 :=
        fun h => (WithTop.untop₀_eq_zero.mp h).elim (ne_of_gt hpos) hfinite
      change (MeromorphicOn.divisor q univ)⁺ (w n) ≠ 0
      rwa [Function.locallyFinsuppWithin.posPart_apply,
        MeromorphicOn.divisor_apply hq.meromorphicOn (mem_univ _), ho, posPart_def,
        sup_eq_left.mpr hd]
  let B₁ := max |Real.log ‖q 0‖| |Real.log ‖meromorphicTrailingCoeffAt q 0‖|
  let B₂ := Real.posLog ‖p z‖ + Real.log 2
  filter_upwards [eventually_mul_log_add_le_logCounting (posPart_nonneg _) hInf C (B₁ + B₂)]
    with r hr
  have hcount : D.logCounting r ≤ characteristic q⁻¹ ⊤ r := by
    rw [characteristic, Pi.add_apply, logCounting_inv, logCounting_zero]
    exact le_add_of_nonneg_left (proximity_nonneg r)
  have hinv : characteristic q⁻¹ ⊤ r - characteristic q ⊤ r ≤ B₁ := by
    simpa only [neg_sub, B₁] using
      (neg_le_abs _).trans (characteristic_sub_characteristic_inv_le (R := r) hq)
  have hshift : characteristic q ⊤ r - characteristic p ⊤ r ≤ B₂ := by
    simpa only [neg_sub, B₂] using
      (neg_le_abs _).trans (abs_characteristic_sub_characteristic_shift_le (r := r) (a₀ := p z) hp)
  linarith

/-- The characteristic of the exponential pullback of a nonconstant meromorphic function
eventually dominates every prescribed multiple of `log`. -/
public theorem eventually_mul_log_le_characteristic_comp_exp {f : ℂ → ℂ}
    (hf : Meromorphic f) (hnc : ∀ a : ℂ, ¬ f =ᶠ[codiscrete ℂ] (fun _ => a)) (C : ℝ) :
    ∀ᶠ r in atTop, C * Real.log r ≤ characteristic (f ∘ Complex.exp) ⊤ r := by
  refine eventually_mul_log_le_characteristic_of_periodic (meromorphic_comp_exp hf)
    (periodic_comp_exp f) ?_ (fun a ha => hnc a ?_) C
  · exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  · exact (eventuallyEq_comp_exp_codiscrete_iff hf (Meromorphic.const a)).mp ha

end AbcDConjecture.Green
