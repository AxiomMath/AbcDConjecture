/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.LinearForms.JointRadical
public import AbcDConjecture.Vojta.Unbounded.Switch.AsymptoticBounds
public import AbcDConjecture.Vojta.Unbounded.Switch.BoundedHeightField
public import AbcDConjecture.Vojta.Unbounded.Transfer.NegligibleFieldCost
import AbcDConjecture.Transcendence.Arith.Gauge.Basic
import AbcDConjecture.Transcendence.Arith.Gauge.Defs
import AbcDConjecture.Transcendence.Arith.Gauge.NF
import AbcDConjecture.Transcendence.Arith.Gauge.NFLaws
import AbcDConjecture.Transcendence.Arith.Place.Defs
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.LocalPenalty
import AbcDConjecture.Vojta.Unbounded.Switch.AsymptoticJointRadical
import AbcDConjecture.Vojta.Unbounded.Switch.BelyiChangeOfVariables
import AbcDConjecture.Vojta.Unbounded.Switch.Compactness
import AbcDConjecture.Vojta.Unbounded.Switch.LocalSteps
import AbcDConjecture.Vojta.Unbounded.Switch.PlaceSums
import AbcDConjecture.Vojta.Unbounded.Switch.RadicalOutsideAdmissiblePlaces
import AbcDConjecture.Vojta.Unbounded.Switch.SeparatedChart
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.SplitIfs

/-!
# Separated Jacobian bound

A Belyi polynomial changes variables in the translated charts. The local estimates sum to a
global estimate because the correction cancels by the product formula. The asymptotic
joint-radical bound controls the difference between the sum of heights and the joint radical.
-/

namespace AbcDConjecture.Vojta.Unbounded.Switch

open Separated Stage AbcDConjecture.Vojta.Geometry AbcDConjecture.Transcendence.Arith Filter
open Real (log)

private lemma collect {K ι : Type} [Field K] [NumberField K] [Fintype ι]
    {S : Finset (Place K)} {C : Error} {z : ι → K} {e : K} {a : Place K → K}
    (hC : 0 ≤ C) (hz : Gauge.Light (LinearForms.jointRad z))
    (ha : ∀ v : Place K, log (v.abv (a v)) + log (v.abv e) ≤
      C v.base + ∑ i, log (max (v.abv (z i)) 1))
    (ho : ∀ v ∉ S, log (v.abv e) + LinearForms.jointRad z v ≤ 0) :
    (∑ v ∈ S, v.weight * (log (v.abv (a v)) - ArithmeticJacobian.step v)) +
      Gauge.mean (LinearForms.jointRad z) ≤
      (∑ᶠ b, C b) + ∑ i, NumberField.absLogHeight₁ (z i) := by
  classical
  let f (v : Place K) := if v ∈ S then log (v.abv (a v)) - ArithmeticJacobian.step v else 0
  have hf : Gauge.HasMean f
      (∑ v ∈ S, v.weight * (log (v.abv (a v)) - ArithmeticJacobian.step v)) := by
    have h (v) (hv : v ∉ S) : f v = 0 := ite_eq_right hv
    convert hasMean_of_support h using 1
    exact Finset.sum_congr rfl (fun v hv => by rw [show f v = _ from ite_eq_left hv])
  have he : Gauge.HasMean (fun v : Place K => log (v.abv e)) 0 :=
    Gauge.hasMean_log e
  have hl := (hf.add he).add hz.hasMean
  rw [add_zero] at hl
  refine hl.le ((hasMean_base K C).add
    (Gauge.hasMean_sum (fun i _ => hasMean_log_one (z i)))) (fun v => ?_)
  dsimp only [f]
  split_ifs with hv
  · linarith only [ha v, rad_le z v]
  · rw [zero_add]
    exact (ho v hv).trans (add_nonneg (hC _)
      (Finset.sum_nonneg fun i _ => Real.log_nonneg (le_max_right _ _)))

/-- Separated-chart estimate at any stage with negligible field cost. -/
public theorem separatedJacobianBound (hj : LinearForms.JointRadicalBound) (s : Stage)
    (hc : NegligibleFieldCost s.u s.H s.F) : s.SeparatedJacobianBound := by
  intro ι _ _ x hx J hsep S hS ε hε
  obtain ⟨z, e, h⟩ := exists_linkage hx hsep
  obtain ⟨C, hC, ha⟩ := chart_bound h
  filter_upwards [
    ha, outside_bound h hS, eventually_light h.independent,
    joint_bound hj hc h.independent (half_pos hε),
    s.tends.eventually (eventually_ge_atTop ((∑ᶠ b, C b) / (ε / 2)))]
    with t ha' ho hz ht he j hj'
  have hcollect := collect (a := fun v => s.ev (j v) t) hC hz (fun v => ha' v _ (hj' v)) ho
  rw [div_le_iff₀' (half_pos hε)] at he
  linarith only [hcollect, ht, he]

end AbcDConjecture.Vojta.Unbounded.Switch
