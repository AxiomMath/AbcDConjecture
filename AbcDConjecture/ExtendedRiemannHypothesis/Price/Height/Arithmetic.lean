/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Gauge.Basic
public import AbcDConjecture.Transcendence.Arith.Gauge.NF
public import AbcDConjecture.Transcendence.Arith.Gauge.NFLaws
public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import AbcDConjecture.Transcendence.Arith.Gauge.Defs
import AbcDConjecture.Transcendence.Arith.Gauge.Minkowski
import AbcDConjecture.Transcendence.Arith.Place.Approx
import AbcDConjecture.Transcendence.Arith.Place.Budget
import AbcDConjecture.Transcendence.Arith.Place.Product
import AbcDConjecture.Transcendence.Arith.Place.Value
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.Cofinite

/-!
# Rescaling and gluing at places of a number field

`rescale` uses Minkowski's theorem to make a tensor integral while bounding the scaling factor at
every infinite place. The weighted mean of the prescribed logarithmic bounds must be negative
enough to absorb a discriminant-dependent loss.

`glue` combines local approximations by finite-place approximation: the multiplying coefficients
are close to one at the designated place and close to zero at the others. `hasMean_of_support`
computes the weighted mean when the finite-place contribution has finite support.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.ExtendedRiemannHypothesis.Price.Height

open Real Filter NumberField
open AbcDConjecture.Transcendence.Arith Gauge

variable {K X : Type} [Field K] [NumberField K] [Finite X]

/-- The discriminant-dependent loss in the scalar bound. -/
def cost (K : Type) [Field K] [NumberField K] : ℝ :=
  |log (discr K)| / Module.finrank ℚ K + 1

/-- When the mean of the prescribed logarithmic bounds is below `-cost K`,
there is a nonzero scalar making all entries of `U` integral and satisfying
the inverse bounds at the infinite places. -/
theorem rescale {U : X → K} (hU : U ≠ 0)
    {r : Place K → ℝ} {μ : ℝ} (hr : HasMean r μ) (hμ : μ < -cost K)
    (hu : ∀ (v : FinPlace K) (x : X), v.abv (U x) ≤ exp (r (.fin v))) :
    ∃ c : K, c ≠ 0 ∧ (∀ x, IsIntegral ℤ ((c • U) x)) ∧
      ∀ w : InfinitePlace K, w c ≤ exp (-r (.inf w)) := by
  classical
  let R (v : Place K) := if v.IsInf then r v else log (v.abvMax U)
  have hfinite := Set.finite_range U
  have hR : Light R := by
    rw [light_iff_eventually, Place.eventually_iff_fin]
    filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_abvMax hfinite hU)] with v hv
    simp [R, hv]
  have hpos (v : Place K) := v.abvMax_pos hfinite hU
  have hRle : mean R ≤ μ := hR.hasMean.le hr (by
    rintro (w | v)
    · simp [R]
    · simp only [R, Place.not_isInf_fin, ite_false]
      exact (log_le_iff_le_exp (hpos _)).mpr (Place.abvMax_le _ (exp_pos _).le (hu v)))
  have hcost : cost K < -μ := by simpa only [neg_neg] using neg_lt_neg hμ
  have hm : cost K < mean (fun v => -R v) := by
    rw [mean_neg hR]
    exact hcost.trans_le (neg_le_neg hRle)
  have hexp (v : Place K) (hv : ¬ v.IsInf) : exp (-R v) = (v.abvMax U)⁻¹ := by
    rw [exp_neg, show R v = log (v.abvMax U) from ite_eq_right hv, exp_log (hpos v)]
  have hexact (v : Place K) (hv : ¬ v.IsInf) : ∃ a, v.abv a = exp (-R v) := by
    have : Nonempty X := (Function.ne_iff.mp hU).nonempty
    obtain ⟨x, hx⟩ := v.exists_eq_abvMax hfinite
    exact ⟨(U x)⁻¹, by rw [map_inv₀, hx, hexp v hv]⟩
  obtain ⟨c, hc, h⟩ := exists_small_scalar hR.neg hexact hm
  refine ⟨c, hc, fun x => ?_, fun w => by
    simpa [R, InfinitePlace.coe_apply] using h (.inf w)⟩
  rw [FinPlace.isIntegral_iff]
  intro v
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  have hv := h (.fin v)
  rw [hexp _ (by simp)] at hv
  exact (mul_le_mul hv (Place.le_abvMax _ hfinite x)
    (v.abv.nonneg _) (inv_nonneg.mpr (hpos _).le)).trans (inv_mul_cancel₀ (hpos _).ne').le

/-- Ultrametric inequality for finite places, with a common exponential bound. -/
lemma abv_sum_le (v : FinPlace K) {ι : Type} {s : Finset ι} {f : ι → K} {r : ℝ}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp r) : v.abv (∑ i ∈ s, f i) ≤ exp r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using (exp_pos r).le
  exact (v.isNonarchimedean.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

open Classical in
private lemma cutoff {r : FinPlace K → ℝ} (hr : ∀ᶠ v in cofinite, r v = 0)
    (w : FinPlace K) (z : X → K) :
    ∃ d : K, ∀ v x, v.abv (((if v = w then 1 else 0) - d) * z x) ≤ exp (r v) := by
  -- Choose radii small enough to absorb the denominators of every entry of `z`.
  let M (v : FinPlace K) := max 1 (v.place.abvMax z)
  let R v := exp (r v) / M v
  have hM v : 0 < M v := zero_lt_one.trans_le (le_max_left ..)
  have hR v : 0 < R v := div_pos (exp_pos _) (hM v)
  have event : ∀ᶠ v in cofinite, 1 ≤ R v := by
    filter_upwards [hr, Place.eventually_iff_fin.mp
      (Place.eventually_abvMax_le_one (Set.finite_range z))] with v hv hv'
    simp [R, M, hv, max_eq_left hv']
  obtain ⟨d, hone, hoff⟩ := FinPlace.integral_cutoff (Set.finite_singleton w)
    (fun v _ => hR v) hR event
  refine ⟨(d : K), fun v x => ?_⟩
  rw [map_mul]
  have hx : v.abv (z x) ≤ M v :=
    (v.place.le_abvMax (Set.finite_range z) x).trans (le_max_right ..)
  refine (mul_le_mul_of_nonneg_left hx (v.abv.nonneg _)).trans ((le_div_iff₀ (hM v)).mp ?_)
  by_cases hv : v = w
  · rw [ite_eq_left hv, ← neg_sub, map_neg_eq_map]
    exact (hone v hv).le
  · rw [ite_eq_right hv, zero_sub, map_neg_eq_map]
    exact hoff v hv

/-- Patch one approximant per place in `s` by taking a linear combination.
Outside `s`, the integrality of `T` supplies the bound of one. -/
lemma glue {s : Finset (FinPlace K)} {r : FinPlace K → ℝ} (hr : ∀ v ∉ s, r v = 0)
    {T : X → K} (hi : ∀ x, IsIntegral ℤ (T x)) {Z : s → X → K}
    (h : ∀ (w : s) x, w.val.abv ((T - Z w) x) ≤ exp (r w)) :
    ∃ d : s → K, ∀ v x, v.abv ((T - ∑ w, d w • Z w) x) ≤ exp (r v) := by
  classical
  have he := s.eventually_cofinite_notMem.mono hr
  choose d hd using fun w : s => cutoff he w (Z w)
  refine ⟨d, fun v x => ?_⟩
  rw [Pi.sub_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  let y := ∑ w : s, (if v = (w : FinPlace K) then (1 : K) else 0) * Z w x
  rw [← sub_add_sub_cancel (T x) y]
  refine (v.isNonarchimedean ..).trans (max_le ?_ ?_)
  · by_cases hv : v ∈ s
    · have hy : y = Z ⟨v, hv⟩ x := by
        simpa only [y, Subtype.ext_iff, Finset.mem_univ, ite_true] using
          (Finset.sum_boole_mul Finset.univ (fun w : s => Z w x) (⟨v, hv⟩ : s))
      rw [hy]
      exact h ⟨v, hv⟩ x
    · have hy : y = 0 := Finset.sum_eq_zero (fun w _ => by
        rw [ite_eq_right (show v ≠ w from fun e => hv (e ▸ w.property)), zero_mul])
      rw [hy, sub_zero, hr v hv, exp_zero]
      exact (FinPlace.isIntegral_iff _).mp (hi x) v
  · unfold y
    rw [← Finset.sum_sub_distrib]
    exact abv_sum_le v fun w _ => by rw [← sub_mul]; exact hd w v x

/-- Expand the weighted mean into the contributions of the infinite places and
of the finite places in `s`. -/
lemma hasMean_of_support (s : Finset (FinPlace K))
    {r : Place K → ℝ} (hr : ∀ v ∉ s, r (.fin v) = 0) :
    HasMean r ((∑ v : s, v.val.place.weight * r (.fin v)) +
      ∑ w : InfinitePlace K, (Place.inf w).weight * r (.inf w)) := by
  have h : Light r := by
    rw [light_iff_eventually, Place.eventually_iff_fin]
    exact s.eventually_cofinite_notMem.mono hr
  refine ⟨h, ?_⟩
  have hs := Function.HasFiniteSupport.fun_mul_right
    (fun v : Place K => v.weight) h.hasFiniteSupport
  rw [Gauge.mean_place, Place.finsum_split hs, add_comm,
    Finset.sum_coe_sort s (fun v => (Place.fin v).weight * r (.fin v)),
    finsum_eq_sum_of_support_subset _ (s := s)]
  intro v hv
  by_contra hvs
  exact hv (by simp only [hr v hvs, mul_zero])

end AbcDConjecture.ExtendedRiemannHypothesis.Price.Height
