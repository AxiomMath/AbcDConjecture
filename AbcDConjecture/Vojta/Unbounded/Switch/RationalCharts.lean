/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Switch.AsymptoticBounds
public import AbcDConjecture.Vojta.Unbounded.Switch.BoundedHeightField
public import AbcDConjecture.Vojta.Unbounded.Switch.DominationCriterion
public import AbcDConjecture.Vojta.Unbounded.Transfer.JacobianInequalities
public import AbcDConjecture.Vojta.Unbounded.Transfer.NegligibleFieldCost
import AbcDConjecture.Transcendence.Arith.Place.Defs
import AbcDConjecture.Transcendence.Arith.Place.Product
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Ramification
import AbcDConjecture.Vojta.Geometry.Ultrafield.Basic
import AbcDConjecture.Vojta.Unbounded.Switch.AdmissibleSupport
import AbcDConjecture.Vojta.Unbounded.Switch.ExtendVolume
import AbcDConjecture.Vojta.Unbounded.Switch.FiniteChartFamily
import AbcDConjecture.Vojta.Unbounded.Switch.LocalComparison
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Order.Filter.Defs
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring.Basic

/-!
# Jacobian bounds on arbitrary rational charts

Valuative domination compares rational charts with generated expressions on a finite set of
active places. The product formula cancels the common normalization of the chart Jacobians.
The rational function field embeds into the bounded-height working field, so a bound for
generated expressions on each stage implies the rational Jacobian inequality.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Switch

open AbcDConjecture.Transcendence.Arith AbcDConjecture.Vojta.Geometry Filter

namespace RationalCharts

variable {s : Stage} {I A : Type} (m : Menu s I A)

private lemma sum_score (i : s.ι) (S : Finset (Place (s.F i)))
    (out : ∀ v ∉ S, ∀ t ∈ m.tests, v.abv (s.ev t i) = 1)
    (sel : Place (s.F i) → A) :
    ∑ᶠ v : Place (s.F i), v.weight * m.score i v (sel v) =
      ∑ v ∈ S, v.weight * (loc m.scale i v + m.score i v (sel v)) := by
  have scale : ∑ v ∈ S, v.weight * loc m.scale i v = 0 := by
    refine Eq.trans ?_ (Place.product_formula (s.ev m.scale i))
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro v hv
    by_contra h
    exact hv (by simp [loc, out v h _ m.mem_scale])
  simp_rw [mul_add, Finset.sum_add_distrib, scale, zero_add]
  refine finsum_eq_sum_of_support_subset _ ?_
  intro v hv
  by_contra h
  apply hv
  dsimp only
  rw [Menu.score, out v h _ (m.mem_J _), Real.log_one, ArithmeticJacobian.penalty_of_unit,
    sub_zero, mul_zero]
  exact fun k => out v h _ (m.mem_f _ k)

private lemma bound [Finite I] [Finite A]
    (hd : ValuativeDominationCriterion) (hg : s.GeneratedJacobianBound) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in s.u, ∀ sel : Place (s.F i) → A,
      ∑ᶠ v : Place (s.F i), v.weight * m.score i v (sel v) ≤ ε * s.H i := by
  classical
  let := Fintype.ofFinite I
  have hδ : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨c, S, hc, hS, active, outside, slack⟩ := m.exists_admissible_support hδ
  obtain ⟨J, gen, compare⟩ := m.exists_comparison hc hd
  filter_upwards [outside, slack, compare, hg I m.x m.independent J gen S hS _ hδ]
    with i out hw hc' hj sel
  choose j mem h using hc'
  rw [sum_score m i (S i) out]
  refine le_trans (Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left
    (h v (sel v) (active _ v hv)) v.weight_pos.le)) ?_
  simp_rw [mul_add, mul_left_comm _ (2 : ℝ), Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (add_le_add (hj j mem) (mul_le_mul_of_nonneg_left hw zero_le_two)).trans_eq (by ring)

private lemma factors (s : Stage) {K : Type} [Field K] [CharZero K]
    (φ : K →+* Ultrafield s.u s.F)
    (hφ : ∀ x : K, ∃ C, ∀ᶠ i in s.u, NumberField.absLogHeight₁ ((φ x).rep i) ≤ C * s.H i) :
    ∃ ψ : K →ₐ[ℚ] s.K, ∀ x : K, (φ x).rep = s.ev (ψ x) := by
  choose f hf using fun x => s.inc_range.mpr (hφ x)
  let g : K →+* s.K := {
    toFun := f
    map_one' := s.inc.injective (by simp [hf])
    map_zero' := s.inc.injective (by simp [hf])
    map_mul' := fun _ _ => s.inc.injective (by simp [hf])
    map_add' := fun _ _ => s.inc.injective (by simp [hf])
  }
  exact ⟨g.toRatAlgHom, fun x => by rw [← hf x]; rfl⟩

end RationalCharts

/-- The generated Jacobian bound on stages of negligible field cost implies the rational
Jacobian bound, provided the valuative domination criterion holds. -/
public theorem rationalJacobianBound_of_generated (hd : ValuativeDominationCriterion)
    (hg : ∀ s : Stage, NegligibleFieldCost s.u s.H s.F → s.GeneratedJacobianBound) :
    RationalJacobianBound := by
  intro ι K F _ _ _ _ _ u H hlim cheap φ hφ I _ _ x hx top b A _ _ f hf J hJ hJ0 ε hε
  let s : Stage := { F := F, u := u, H := H, tends := hlim, ι := ι }
  obtain ⟨ψ, hψ⟩ := RationalCharts.factors s φ hφ
  obtain ⟨m, hmf, hmJ⟩ := RationalCharts.exists_menu ψ x hx top b f hf J hJ hJ0
  have good := RationalCharts.bound m hd (hg s cheap) hε
  simp only [RationalCharts.Menu.score, hmJ, hmf, Function.comp_apply, ← hψ] at good
  exact good

end AbcDConjecture.Vojta.Unbounded.Switch
