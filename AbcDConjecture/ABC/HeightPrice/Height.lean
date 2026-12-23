/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.HeightPrice.Offers
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Defs
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Height.ArchOnly
public import AbcDConjecture.Transcendence.Arith.Gauge.Basic
public import AbcDConjecture.Transcendence.Arith.Gauge.Defs
public import AbcDConjecture.Transcendence.Arith.Gauge.NF
public import AbcDConjecture.Transcendence.Arith.Gauge.NFLaws
public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import AbcDConjecture.Transcendence.Tensor.Flat.Defs
public import AbcDConjecture.Transcendence.Tensor.Layout
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import AbcDConjecture.ABC.HeightPrice.Glue
import AbcDConjecture.ABC.HeightPrice.Patched
import AbcDConjecture.ExtendedRiemannHypothesis.Price.Height.Amp
import AbcDConjecture.Transcendence.Arith.Place.Value
import AbcDConjecture.Transcendence.Tensor.Layout.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# All-places tensor-power height obstruction

By gluing on a sufficiently large fixed power we get two cheaper
corrections (finite, infinite). The patched obstruction applies.
-/

namespace AbcDConjecture.ABC.HeightPrice

open Real NumberField Filter
open AbcDConjecture.Transcendence Tensor Arith Gauge
open AbcDConjecture.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]
variable [Finite X] {T : X → K}

public theorem blend_mean {a b : Place K → ℝ} {A B : ℝ}
    (ha : HasMean a A) (hb : HasMean b B) (θ : ℝ) :
    HasMean (fun v => blend v θ (a v) (b v)) ((1 - θ) * A + θ * B + 2) :=
  ((ha.const_mul _).add (hb.const_mul _)).add (hasMean_arch _)

omit [Finite X] in
private theorem exists_bound {a : Place K → ℝ} (ha : Light a)
    (hi : ∀ x, IsIntegral ℤ (T x)) :
    ∃ b : Place K → ℝ, Light b ∧ (∀ v, Bound v T (b v)) ∧ (∀ v, a v ≤ b v) := by
  obtain ⟨C, hc, ht⟩ := bound_inf T (fun w => |a (.inf w)|)
  refine ⟨fun v => |a v| + Gauge.arch v C, ha.abs.add (light_arch C), ?_, ?_⟩
  · rintro (w | v) <;> dsimp only
    · rw [ga_inf]
      exact ht w
    · rw [ga_fin, add_zero]
      intro x
      exact ((FinPlace.isIntegral_iff _).mp (hi x) v).trans
        (one_le_exp_iff.mpr (abs_nonneg _))
  · intro v
    refine (le_abs_self _).trans (le_add_of_nonneg_right ?_)
    rcases v with w | v
    · rwa [ga_inf]
    · rw [ga_fin]

/-- If the proposed rates have negative mean, then on each sufficiently large power
of an integral tensor, some place admits no exponentially cheaper correction at its rate.

The rate function has finite support (`Light` via `HasMean`). At finite
places where the rate is zero, the existential in the obstruction is
automatic using `Y = 0`. -/
public theorem height {H : ColdPrice K} (ho : ArchOnly H)
    {s : Finset Plane} {L : Layout Plane X} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hi : ∀ x, IsIntegral ℤ (T x))
    {h : ℝ} (hp : H.val L T = ↑h)
    {a : Place K → ℝ} {μ δ : ℝ} (ha : HasMean a μ) (hμ : μ < 0) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ¬ ∀ v, ∃ Y,
      H.val (L.pow n) Y ≤ ↑((n : ℝ) * h - n * δ) ∧
      Bound v (tpow T n - Y) (n * a v) := by
  obtain ⟨b, hb, ht, hab⟩ := exists_bound ha.1 hi
  obtain ⟨θ, hθ, hneg⟩ := small hμ (mean b - μ)
  have hf := eventually_cofinite.mp (Place.eventually_iff_fin.mp
    (light_iff_eventually.mp ha.1))
  let S := hf.toFinset
  filter_upwards [large (neg_pos.mpr hneg) 3,
    large (mul_pos hθ.1 hδ) (2 * toll s + 1 + θ * overhead s S)]
    with n hn hg
  intro hlocal
  have hi' : ∀ x, IsIntegral ℤ (tpow T n x) := fun x =>
    IsIntegral.prod _ (fun i _ => hi (x i))
  have ha' : ∀ v ∉ S, n * a (.fin v) = 0 := by
    intro v hv
    rw [show a (.fin v) = 0 by simpa [S] using hv, mul_zero]
  have hL' := (L.supp_pow n).trans hL
  obtain ⟨F, A, p⟩ := patch hs hL' S hi' (fee_pow hp n)
    (a := fun v => n * a v) ha' hlocal
  have hm := blend_mean ((ha.const_mul n).add (hasMean_arch 1))
    ((hb.hasMean.const_mul n).add (hasMean_arch 1)) θ
  refine p.obstruction ho hs hL' hθ (by linarith only [hg]) (fun v => ?_) (fun v => ?_) hm
    (by linarith only [hn])
  · exact ((ht v).pow n).mono (le_add_of_nonneg_right (by unfold Gauge.arch; split <;> norm_num))
  · gcongr
    exact hab _

end AbcDConjecture.ABC.HeightPrice
