/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Gauge.Defs
public import AbcDConjecture.Transcendence.Arith.Gauge.NF
public import AbcDConjecture.Vojta.Unbounded.LinearForms.JointRadical
public import AbcDConjecture.Vojta.Unbounded.Switch.BoundedHeightField
public import AbcDConjecture.Vojta.Unbounded.Transfer.NegligibleFieldCost
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Order.Filter.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import AbcDConjecture.Vojta.Unbounded.Switch.AlgebraicIndependence
import AbcDConjecture.Vojta.Unbounded.Switch.Evaluation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith.Frontend

/-!
# Joint-radical bound in the asymptotic setting

For an algebraically independent tuple in the bounded-height field, the exceptional polynomial
of the joint-radical bound is eventually nonzero on its chosen representatives.
-/

namespace AbcDConjecture.Vojta.Unbounded.Switch.Separated

open AbcDConjecture.Transcendence.Arith Filter

variable {ι : Type} {s : Stage} {z : ι → s.K}

private lemma avoids [Finite ι] (hz : AlgebraicIndependent ℚ z) :
    ∀ᶠ t in s.u, (∀ i, s.ev (z i) t ≠ 0) ∧ (∀ i, s.ev (z i) t ≠ 1) := by
  refine (eventually_all.mpr (fun i => s.ev_ne_zero (hz.ne_zero i))).and
    (eventually_all.mpr fun i => ?_)
  have h : z i ≠ 1 := by simpa using ne_rat hz i 1
  filter_upwards [s.ev_ne_zero (sub_ne_zero.mpr h), s.ev_sub (z i) 1, s.ev_one]
    with t ht ht' ht''
  rwa [ht', ht'', sub_ne_zero] at ht

/-- The joint radical of the evaluated tuple eventually has finite support. -/
public lemma eventually_light [Finite ι] (hz : AlgebraicIndependent ℚ z) :
    ∀ᶠ t in s.u, Gauge.Light (LinearForms.jointRad (fun i => s.ev (z i) t)) :=
  (avoids hz).mono fun _ ht => LinearForms.light_jointRad ht.1 ht.2

variable [Fintype ι]

private lemma scale_bound (z : ι → s.K) :
    ∃ A, 0 < A ∧ ∀ᶠ t in s.u,
      (∑ i, NumberField.absLogHeight₁ (s.ev (z i) t)) ≤ A * s.H t := by
  choose c hc using fun i => s.ev_height (z i)
  refine ⟨max 1 (∑ i, c i), zero_lt_one.trans_le (le_max_left ..), ?_⟩
  filter_upwards [eventually_all.mpr hc, s.tends.eventually_ge_atTop 0] with t ht ht'
  refine (Finset.sum_le_sum (fun i _ => ht i)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) ht'

/-- With negligible field cost, the sum of the absolute logarithmic heights of the evaluated
tuple is eventually at most the mean joint radical plus `ε` times the height scale. -/
public lemma joint_bound (hj : LinearForms.JointRadicalBound) (hc : NegligibleFieldCost s.u s.H s.F)
    (hz : AlgebraicIndependent ℚ z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in s.u, (∑ i, NumberField.absLogHeight₁ (s.ev (z i) t)) ≤
      Gauge.mean (LinearForms.jointRad (fun i => s.ev (z i) t)) + ε * s.H t := by
  obtain ⟨A, hA, hscale⟩ := scale_bound z
  let η := (ε / 2) / A
  have hη : 0 < η := div_pos (half_pos hε) hA
  obtain ⟨P, hP, hj⟩ := hj ι η hη
  choose! C hC using hj
  have hzP : MvPolynomial.aeval z P ≠ 0 :=
    fun he => hP (hz (he.trans (map_zero _).symm))
  obtain ⟨r, hr, hc⟩ := hc
  filter_upwards [hc (fun u => C u / (ε / 2)), avoids hz, s.ev_ne_zero hzP, s.ev_aeval_mv z P,
    hscale] with t ht ht0 htP he hb
  rw [he] at htP
  have h := hC (r t) (hr t) (s.F t) _ htP ht0.1 ht0.2
  have hg := mul_le_mul_of_nonneg_left hb hη.le
  rw [← mul_assoc, show η * A = ε / 2 from div_mul_cancel₀ _ hA.ne'] at hg
  rw [div_mul_eq_mul_div, div_le_iff₀' (half_pos hε)] at ht
  linarith only [h, hg, ht]

end AbcDConjecture.Vojta.Unbounded.Switch.Separated
