/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
public import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.LocallyFinsupp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrability.PosLog
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.Finite

/-! # Projective height of a normalized meromorphic tuple

The characteristic adds the circle average of the maximum of the positive log norms
of the coordinates to the logarithmic counting function of the common pole envelope. Scalar Jensen
bounds both the counting function of a coordinate's zeros after clearing poles and the height
in terms of any common meromorphic multiple of the normalized coordinates.
-/

public section

open Filter Function MeromorphicOn Real Set ValueDistribution
open scoped BigOperators

namespace AbcDConjecture.Green

variable {q : ℕ} {y g : Fin q → ℂ → ℂ} {D : ℂ → ℂ} {r : ℝ}

/-- The pointwise maximum of the pole divisors of the coordinates, with empty maximum zero. -/
@[expose]
noncomputable def poleEnvelope (y : Fin q → ℂ → ℂ) : locallyFinsupp ℂ ℤ :=
  Finset.univ.fold max 0 fun i ↦ (divisor (y i) univ)⁻

/-- At a point, the envelope takes the largest of the coordinate pole orders and zero. -/
theorem poleEnvelope_apply (y : Fin q → ℂ → ℂ) (z : ℂ) :
    poleEnvelope y z = Finset.univ.fold max 0 (fun i ↦ (divisor (y i) univ z)⁻) := by
  unfold poleEnvelope
  generalize Finset.univ (α := Fin q) = s
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.fold_insert hi, Finset.fold_insert hi, locallyFinsuppWithin.max_apply, ih,
      locallyFinsuppWithin.negPart_apply]

/-- Each coordinate's pole divisor is bounded by the envelope. -/
theorem negPart_divisor_le_poleEnvelope (y : Fin q → ℂ → ℂ) (i : Fin q) :
    (divisor (y i) univ)⁻ ≤ poleEnvelope y := by
  apply locallyFinsuppWithin.le_def.mpr
  intro z
  rw [poleEnvelope_apply, locallyFinsuppWithin.negPart_apply]
  exact (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

/-- The pointwise maximum of `log⁺` of the coordinate norms, with empty maximum zero. -/
@[expose] noncomputable def maxPosLog (y : Fin q → ℂ → ℂ) (z : ℂ) : ℝ :=
  Finset.univ.fold max 0 fun i ↦ log⁺ ‖y i z‖

/-- The circle average of the pointwise maximum of `log⁺` of the coordinate norms. -/
@[expose] noncomputable def curveProximity (y : Fin q → ℂ → ℂ) (r : ℝ) : ℝ :=
  circleAverage (maxPosLog y) 0 r

/-- Projective characteristic in a chart with a normalized coordinate: the projective
proximity plus the logarithmic counting function of the pole envelope. -/
@[expose]
noncomputable def curveHeight (y : Fin q → ℂ → ℂ) (r : ℝ) : ℝ :=
  curveProximity y r + (poleEnvelope y).logCounting r

private theorem circleIntegrable_max {u v : ℂ → ℝ}
    (hu : CircleIntegrable u 0 r) (hv : CircleIntegrable v 0 r) :
    CircleIntegrable (fun z ↦ max (u z) (v z)) 0 r := by
  rw [circleIntegrable_def] at hu hv ⊢
  exact ⟨hu.1.sup hv.1, hu.2.sup hv.2⟩

private theorem circleIntegrable_maxPosLog (hy : ∀ i, Meromorphic (y i)) :
    CircleIntegrable (maxPosLog y) 0 r := by
  unfold maxPosLog
  generalize Finset.univ (α := Fin q) = s
  induction s using Finset.induction_on with
  | empty => simp [circleIntegrable_def]
  | insert i s hi ih =>
    simp only [Finset.fold_insert hi]
    exact circleIntegrable_max (hy i).meromorphicOn.circleIntegrable_posLog_norm ih

private theorem log_le_curveProximity (hy : ∀ i, Meromorphic (y i)) (i : Fin q) (hr : 0 ≤ r) :
    circleAverage (fun z ↦ log ‖y i z‖) 0 r ≤ curveProximity y r := by
  apply circleAverage_mono ((hy i).meromorphicOn.circleIntegrable_log_norm_of_nonneg hr)
    (circleIntegrable_maxPosLog hy)
  intro z _
  exact (le_max_right 0 _).trans
    ((Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩))

/-- The scalar characteristic of a coordinate is at most the projective characteristic. -/
theorem characteristic_le_curveHeight (hy : ∀ i, Meromorphic (y i)) (i : Fin q) (hr : 1 ≤ r) :
    characteristic (y i) ⊤ r ≤ curveHeight y r := by
  change proximity (y i) ⊤ r + ValueDistribution.logCounting (y i) ⊤ r ≤ _
  rw [logCounting_top, curveHeight]
  apply add_le_add _ (locallyFinsuppWithin.logCounting_le (negPart_divisor_le_poleEnvelope y i) hr)
  rw [proximity_top, curveProximity]
  apply circleAverage_mono (hy i).meromorphicOn.circleIntegrable_posLog_norm
    (circleIntegrable_maxPosLog hy)
  intro z _
  exact (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

/-- Jensen bounds the counting function of the effective coordinate divisor after adding the
pole envelope. The additive error is minus the log norm of the trailing coefficient at zero. -/
theorem logCounting_divisor_add_poleEnvelope_le_curveHeight
    (hy : ∀ i, Meromorphic (y i)) (i : Fin q) (hr : 1 ≤ r) :
    (divisor (y i) univ + poleEnvelope y).logCounting r ≤
      curveHeight y r - log ‖meromorphicTrailingCoeffAt (y i) 0‖ := by
  rw [map_add, Pi.add_apply, locallyFinsuppWithin.logCounting_divisor_eq_circleAverage_sub_const
    (hy i) (by linarith : r ≠ 0), curveHeight]
  linarith [log_le_curveProximity hy i (by linarith : 0 ≤ r)]

/-- Averaged maximum proximity under a change of normalization. A coordinate equal to one
ensures that the maximum before averaging also controls the common multiplier. -/
theorem curveProximity_add_circleAverage_log_norm_le_sum_proximity
    (hy : ∀ i, Meromorphic (y i)) (hg : ∀ i, Meromorphic (g i)) (hD : Meromorphic D)
    (hD₀ : ∀ᶠ z in codiscrete ℂ, D z ≠ 0) (j : Fin q) (hj : y j =ᶠ[codiscrete ℂ] 1)
    (hmul : ∀ i, g i =ᶠ[codiscrete ℂ] (y i) * D) (hr : 1 ≤ r) :
    curveProximity y r + circleAverage (fun z ↦ log ‖D z‖) 0 r ≤
      ∑ i, proximity (g i) ⊤ r := by
  let u : ℂ → ℝ := fun z ↦ maxPosLog y z + log ‖D z‖
  let v : ℂ → ℝ := fun z ↦ ∑ i, log⁺ ‖g i z‖
  have hu₁ : CircleIntegrable (maxPosLog y) 0 r := circleIntegrable_maxPosLog hy
  have hu₂ : CircleIntegrable (fun z ↦ log ‖D z‖) 0 r :=
    hD.meromorphicOn.circleIntegrable_log_norm_of_nonneg (by linarith)
  have hu : CircleIntegrable u 0 r := hu₁.fun_add hu₂
  have hgi (i : Fin q) : CircleIntegrable (fun z ↦ log⁺ ‖g i z‖) 0 r :=
    (hg i).meromorphicOn.circleIntegrable_posLog_norm
  have hv : CircleIntegrable v 0 r := CircleIntegrable.fun_sum _ fun i _ ↦ hgi i
  have hbound : ∀ᶠ z in codiscrete ℂ, u z ≤ v z := by
    have hmul' : ∀ᶠ z in codiscrete ℂ, ∀ i, g i z = y i z * D z :=
      eventually_all.mpr hmul
    filter_upwards [hj, hD₀, hmul'] with z hzj hzD hzg
    have hgi_le (i : Fin q) : log ‖g i z‖ ≤ v z :=
      (le_max_right 0 _).trans (Finset.single_le_sum
        (fun k _ ↦ posLog_nonneg (x := ‖g k z‖)) (Finset.mem_univ i))
    -- The normalized coordinate controls the zero baseline of the maximum.
    have hjD : g j z = D z := by simpa [show y j z = 1 from hzj] using hzg j
    have hD_le : log ‖D z‖ ≤ v z := hjD ▸ hgi_le j
    change maxPosLog y z + log ‖D z‖ ≤ v z
    apply le_sub_iff_add_le.mp
    apply (Finset.fold_max_le _).mpr
    refine ⟨sub_nonneg.mpr hD_le, fun i _ ↦ ?_⟩
    rw [posLog_apply]
    refine max_le (sub_nonneg.mpr hD_le) ?_
    by_cases hi : y i z = 0
    · simpa [hi] using sub_nonneg.mpr hD_le
    · apply le_sub_iff_add_le.mpr
      rw [← log_mul (norm_ne_zero_iff.mpr hi) (norm_ne_zero_iff.mpr hzD), ← norm_mul, ← hzg i]
      exact hgi_le i
  have hcongr : (fun z ↦ max (u z) (v z)) =ᶠ[codiscreteWithin (Metric.sphere 0 |r|)] v :=
    (hbound.mono fun _ h ↦ max_eq_right h).filter_mono
      ((codiscreteWithin_le_codiscrete_inf_principal _).trans inf_le_left)
  calc
    _ = circleAverage u 0 r := (circleAverage_fun_add hu₁ hu₂).symm
    _ ≤ circleAverage (fun z ↦ max (u z) (v z)) 0 r :=
      circleAverage_mono hu (circleIntegrable_max hu hv) fun z _ ↦ le_max_left _ _
    _ = circleAverage v 0 r := circleAverage_congr_codiscreteWithin hcongr (by linarith)
    _ = _ := by
      simpa only [v, proximity_top] using circleAverage_fun_sum (fun i _ ↦ hgi i)

/-- The denominator form of the height bound, with its radius-independent Jensen error. -/
theorem curveHeight_le_sum_proximity_add_logCounting
    (hy : ∀ i, Meromorphic (y i)) (hg : ∀ i, Meromorphic (g i)) (hD : Meromorphic D)
    (hD₀ : ∀ᶠ z in codiscrete ℂ, D z ≠ 0) (j : Fin q) (hj : y j =ᶠ[codiscrete ℂ] 1)
    (hmul : ∀ i, g i =ᶠ[codiscrete ℂ] (y i) * D) (hr : 1 ≤ r) :
    curveHeight y r ≤ ∑ i, proximity (g i) ⊤ r +
      (poleEnvelope y - divisor D univ).logCounting r - log ‖meromorphicTrailingCoeffAt D 0‖ := by
  have h := curveProximity_add_circleAverage_log_norm_le_sum_proximity hy hg hD hD₀ j hj hmul hr
  have hJ := locallyFinsuppWithin.logCounting_divisor_eq_circleAverage_sub_const hD
    (by linarith : r ≠ 0)
  rw [curveHeight, map_sub, Pi.sub_apply]
  linarith

/-- The projective characteristic dominates each scalar characteristic and bounds each
shifted coordinate divisor. A common meromorphic multiple gives the reverse height bound
with a divisor counting term and the explicit Jensen constant. -/
theorem curveHeight_bounds
    (hy : ∀ i, Meromorphic (y i)) (hg : ∀ i, Meromorphic (g i)) (hD : Meromorphic D)
    (hD₀ : ∀ᶠ z in codiscrete ℂ, D z ≠ 0) (j : Fin q) (hj : y j =ᶠ[codiscrete ℂ] 1)
    (hmul : ∀ i, g i =ᶠ[codiscrete ℂ] (y i) * D) (hr : 1 ≤ r) :
    (∀ i, characteristic (y i) ⊤ r ≤ curveHeight y r) ∧
    (∀ i, (divisor (y i) univ + poleEnvelope y).logCounting r ≤
      curveHeight y r - log ‖meromorphicTrailingCoeffAt (y i) 0‖) ∧
    curveHeight y r ≤ ∑ i, proximity (g i) ⊤ r +
      (poleEnvelope y - divisor D univ).logCounting r - log ‖meromorphicTrailingCoeffAt D 0‖ :=
  ⟨fun i ↦ characteristic_le_curveHeight hy i hr,
    fun i ↦ logCounting_divisor_add_poleEnvelope_le_curveHeight hy i hr,
    curveHeight_le_sum_proximity_add_logCounting hy hg hD hD₀ j hj hmul hr⟩

end AbcDConjecture.Green
