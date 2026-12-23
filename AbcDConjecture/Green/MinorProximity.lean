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
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.DiscreteSubset
import AbcDConjecture.Green.HigherLog
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Order.Filter.Basic

/-!
# Proximity bounds for meromorphic determinants

The Leibniz formula bounds the proximity of a determinant by a finite sum of entry proximities
and a constant. This applies to minors whose entries are higher logarithmic derivatives, using
any common upper bound for the characteristics of the column functions.
-/

namespace AbcDConjecture.Green

open Asymptotics Filter MeasureTheory Real ValueDistribution
open scoped BigOperators

private theorem proximity_prod_top_le {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ)
    (hg : ∀ i ∈ s, Meromorphic (g i)) :
    proximity (∏ i ∈ s, g i) ⊤ ≤ ∑ i ∈ s, proximity (g i) ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro r
    simp only [Finset.prod_empty, Finset.sum_empty, Pi.one_def, proximity_const, norm_one,
      posLog_one, Pi.zero_apply, le_rfl]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, Meromorphic (g i) := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (proximity_mul_top_le (hg a (Finset.mem_insert_self a s)) (Meromorphic.prod hs)).trans
      (add_le_add le_rfl (ih hs))

private theorem proximity_mul_of_norm_one {g : ℂ → ℂ} {c : ℂ} (hc : ‖c‖ = 1) :
    proximity (fun z ↦ c * g z) ⊤ = proximity g ⊤ := by
  simp only [proximity_top, norm_mul, hc, one_mul]

private theorem norm_perm_sign {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def detSummand (M : ℂ → Matrix ι ι ℂ) (σ : Equiv.Perm ι) : ℂ → ℂ :=
  (fun _ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ)) * ∏ i, (fun z ↦ M z (σ i) i)

private theorem det_eq_sum_detSummand (M : ℂ → Matrix ι ι ℂ) :
    (fun z ↦ (M z).det) = ∑ σ, detSummand M σ := by
  funext z
  simp only [Matrix.det_apply', Finset.sum_apply, detSummand, Pi.mul_apply, Finset.prod_apply]

private theorem meromorphic_detSummand {M : ℂ → Matrix ι ι ℂ}
    (hM : ∀ i j, Meromorphic (fun z ↦ M z i j)) (σ : Equiv.Perm ι) :
    Meromorphic (detSummand M σ) :=
  (Meromorphic.const _).mul (Meromorphic.prod fun i _ ↦ hM (σ i) i)

/-- The proximity of a determinant is bounded by the sum of the proximities of the factors in
its Leibniz expansion, plus the logarithm of the number of permutations. -/
public theorem proximity_det_top_le {M : ℂ → Matrix ι ι ℂ}
    (hM : ∀ i j, Meromorphic (fun z ↦ M z i j)) :
    proximity (fun z ↦ (M z).det) ⊤ ≤
      (∑ σ : Equiv.Perm ι, ∑ i, proximity (fun z ↦ M z (σ i) i) ⊤) +
        (fun _ ↦ Real.log (Fintype.card (Equiv.Perm ι))) := by
  rw [det_eq_sum_detSummand]
  refine (proximity_sum_top_le Finset.univ _ (fun σ _ ↦ meromorphic_detSummand hM σ)).trans ?_
  rw [Finset.card_univ]
  refine add_le_add (Finset.sum_le_sum fun σ _ ↦ ?_) le_rfl
  change proximity (fun z ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (∏ i, fun w ↦ M w (σ i) i) z) ⊤ ≤ _
  rw [proximity_mul_of_norm_one (norm_perm_sign σ)]
  exact proximity_prod_top_le Finset.univ _ fun i _ ↦ hM (σ i) i

private theorem const_isBigO_of_eventually_one_le {l : Filter ℝ} {E : ℝ → ℝ}
    (hE : ∀ᶠ r in l, 1 ≤ E r) (c : ℝ) : (fun _ : ℝ ↦ c) =O[l] E := by
  refine isBigO_iff.mpr ⟨‖c‖, ?_⟩
  filter_upwards [hE] with r hr
  simpa only [mul_one, Real.norm_of_nonneg (zero_le_one.trans hr)] using
    mul_le_mul_of_nonneg_left hr (norm_nonneg c)

/-- An eventual big-O bound for every meromorphic entry also bounds the proximity of the
pointwise determinant. The lower bound on the comparison function absorbs the sum constant. -/
public theorem proximity_det_isBigO {M : ℂ → Matrix ι ι ℂ} {l : Filter ℝ} {E : ℝ → ℝ}
    (hM : ∀ i j, Meromorphic (fun z ↦ M z i j)) (hE : ∀ᶠ r in l, 1 ≤ E r)
    (hentry : ∀ i j, proximity (fun z ↦ M z i j) ⊤ =O[l] E) :
    proximity (fun z ↦ (M z).det) ⊤ =O[l] E := by
  have hsum : (∑ σ : Equiv.Perm ι, ∑ i, proximity (fun z ↦ M z (σ i) i) ⊤) =O[l] E :=
    IsBigO.sum fun σ _ ↦ IsBigO.sum fun i _ ↦ hentry (σ i) i
  refine Filter.Eventually.trans_isBigO (Eventually.of_forall fun r ↦ ?_)
    (hsum.add (const_isBigO_of_eventually_one_le hE (Real.log (Fintype.card (Equiv.Perm ι)))))
  rw [Real.norm_of_nonneg (proximity_nonneg r)]
  exact (proximity_det_top_le hM r).trans (le_abs_self _)

/-- A sign (or any complex constant of norm one) leaves the proximity bound unchanged. -/
public theorem proximity_mul_det_isBigO {M : ℂ → Matrix ι ι ℂ} {l : Filter ℝ} {E : ℝ → ℝ}
    (hM : ∀ i j, Meromorphic (fun z ↦ M z i j)) (hE : ∀ᶠ r in l, 1 ≤ E r)
    (hentry : ∀ i j, proximity (fun z ↦ M z i j) ⊤ =O[l] E) {c : ℂ} (hc : ‖c‖ = 1) :
    proximity (fun z ↦ c * (M z).det) ⊤ =O[l] E := by
  rw [proximity_mul_of_norm_one hc]
  exact proximity_det_isBigO hM hE hentry

/-- A proximity bound on a filter tending to infinity transfers across a codiscrete equality. -/
public theorem proximity_isBigO_of_eventuallyEq_codiscrete {f g : ℂ → ℂ} {l : Filter ℝ}
    {E : ℝ → ℝ} (hl : l ≤ atTop) (hfg : f =ᶠ[codiscrete ℂ] g)
    (hg : proximity g ⊤ =O[l] E) : proximity f ⊤ =O[l] E := by
  apply hg.congr' _ EventuallyEq.rfl
  filter_upwards [hl (eventually_ge_atTop (1 : ℝ))] with r hr
  exact (proximity_congr_codiscrete hfg (zero_lt_one.trans_le hr).ne').symm

private theorem proximity_self_div_top (g : ℂ → ℂ) :
    proximity (fun z ↦ g z / g z) ⊤ = 0 := by
  have h : (fun z ↦ log⁺ ‖g z / g z‖) = fun _ ↦ 0 := by
    funext z
    by_cases hz : g z = 0 <;> simp [hz, div_self]
  rw [proximity_top, h]
  funext r
  exact circleAverage_const 0 0 r

private theorem eventually_one_le_log_add (H : ℝ → ℝ) :
    ∀ᶠ r in atTop, 1 ≤ log⁺ (H r) + Real.log r := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with r hr
  have hlog : 1 ≤ Real.log r := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hr
  exact hlog.trans (le_add_of_nonneg_left posLog_nonneg)

/-- The signed determinant of a finite matrix with entries `fⱼ⁽ᵏⁱ⁾/fⱼ` has the proximity bound
from higher logarithmic derivatives, with their individual characteristics replaced by a common
height. The order-zero rows have zero entry proximity, even at zeros of the raw functions. -/
public theorem proximity_mul_det_iteratedDeriv_div_isBigO_of_higher
    (f : ι → ℂ → ℂ) (k : ι → ℕ) (hf : ∀ j, Meromorphic (f j))
    {H : ℝ → ℝ} (hH : ∀ j r, 1 ≤ r → characteristic (f j) ⊤ r ≤ H r)
    (hHigher : ∀ i j, k i ≠ 0 →
      proximity (fun z ↦ iteratedDeriv (k i) (f j) z / f j z) ⊤ =O[volume.cofinite ⊓ atTop]
        (fun r ↦ log⁺ (characteristic (f j) ⊤ r) + Real.log r))
    {c : ℂ} (hc : ‖c‖ = 1) :
    proximity (fun z ↦ c * (Matrix.of fun i j ↦ iteratedDeriv (k i) (f j) z / f j z).det) ⊤
      =O[volume.cofinite ⊓ atTop] (fun r ↦ log⁺ (H r) + Real.log r) := by
  refine proximity_mul_det_isBigO (M := fun z ↦ Matrix.of fun i j ↦
    iteratedDeriv (k i) (f j) z / f j z) ?_ (mem_inf_of_right (eventually_one_le_log_add H)) ?_ hc
  · intro i j
    simp only [Matrix.of_apply, iteratedDeriv_eq_iterate]
    exact (hf j).iterated_deriv.fun_div (hf j)
  intro i j
  simp only [Matrix.of_apply]
  by_cases hk : k i = 0
  · rw [hk, iteratedDeriv_zero, proximity_self_div_top]
    exact isBigO_zero _ _
  refine (hHigher i j hk).trans (IsBigO.of_norm_eventuallyLE ?_)
  filter_upwards [mem_inf_of_right (eventually_ge_atTop (1 : ℝ))] with r hr
  have hT : 0 ≤ characteristic (f j) ⊤ r := characteristic_nonneg hr
  rw [Real.norm_of_nonneg (add_nonneg posLog_nonneg (Real.log_nonneg hr))]
  exact add_le_add (posLog_le_posLog (neg_one_lt_zero.le.trans hT) (hH j r hr)) le_rfl

/-- As `r → ∞` outside a set of finite measure, the proximity of a signed determinant of
higher logarithmic derivatives is `O(log⁺ (H r) + log r)` for any height `H` dominating the
characteristic of each column function at radii `r ≥ 1`. -/
public theorem proximity_mul_det_iteratedDeriv_div_isBigO
    (f : ι → ℂ → ℂ) (k : ι → ℕ) (hf : ∀ j, Meromorphic (f j))
    {H : ℝ → ℝ} (hH : ∀ j r, 1 ≤ r → characteristic (f j) ⊤ r ≤ H r)
    {c : ℂ} (hc : ‖c‖ = 1) :
    proximity (fun z ↦ c * (Matrix.of fun i j ↦ iteratedDeriv (k i) (f j) z / f j z).det) ⊤
      =O[volume.cofinite ⊓ atTop] (fun r ↦ log⁺ (H r) + Real.log r) :=
  proximity_mul_det_iteratedDeriv_div_isBigO_of_higher f k hf hH
    (fun i j _ ↦ isBigO_proximity_higherLogDeriv (hf j) (k i)) hc

end AbcDConjecture.Green
