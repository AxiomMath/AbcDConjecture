/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Extended.Weights
import AbcDConjecture.Arithmetic.FourTermChart
import AbcDConjecture.Arithmetic.FourTermWeights
import AbcDConjecture.Arithmetic.Relation
import AbcDConjecture.Extended.Four.Component
import AbcDConjecture.Extended.Four.Radical
import AbcDConjecture.Extended.Layers.Transfer
import AbcDConjecture.Geometry.CancellationLine
import AbcDConjecture.Transcendence.Basic
import AbcDConjecture.Vojta.Unbounded.FieldTerms
import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
import AbcDConjecture.Vojta.Unbounded.Four.MinimalException
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CoordinateRing
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CurveField
import AbcDConjecture.Vojta.Unbounded.Four.Plane.Degree
import AbcDConjecture.Vojta.Unbounded.Four.Plane.Places
import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.RingTheory.Radical.Basic

/-! # Theorem 2: the four-term extended inequality -/

namespace AbcDConjecture.Extended

open Transcendence (qbar)
open Vojta.Unbounded (cost minimal_four_term_exception)
open Vojta.Unbounded.Four
open UniqueFactorizationMonoid (radical radical_ne_zero)

/-- Theorem 2: Conjecture 3 holds at level three. -/
public theorem four : Level 3 := by
  classical
  intro ε hε
  have hc : 1 < 1 + ε := lt_add_of_pos_right _ hε
  let E : IntermediateField ℚ qbar := ⊥
  have hD := minimal_four_term_exception.1.1 (1 + ε) hc
  obtain ⟨A, hA⟩ := hD.upper 1 zero_lt_one
  let : DivisorTheory.{0, 0} qbar := FunctionField.divisorTheory
  -- Bound each exceptional equation separately; cancellation lines admit no input tuple.
  have hcomponent (p : bad (1 + ε)) : ∃ C : ℝ, ∀ (x : Fin 4 → ℤ) (y : Fin 2 → qbar),
      IsPrimitiveRelation Finset.univ x →
      (∀ i, coords y i = algebraMap ℚ qbar ((x 0 : ℚ)⁻¹ * x i)) →
      (∀ q : Poly, fourTermCancellationLine q → y ∉ locus q) → y ∈ locus p.1 →
      ((Finset.univ.sup (fun i ↦ (x i).natAbs) : ℕ) : ℝ) ≤
        C * (weightedRadical 0 x : ℝ) ^ (1 + ε) := by
    obtain ⟨s, hs, hp⟩ := p.property
    by_cases hline : fourTermCancellationLine s.poly
    · refine ⟨0, fun _ _ _ _ hlines hy ↦ ?_⟩
      exact (hlines s.poly hline (by simpa only [hp] using hy)).elim
    · have hd : 0 < deg (lineDiv qbar s.f) := by
        rw [s.deg_lineDiv]
        exact_mod_cast s.m_pos
      obtain ⟨C, hC⟩ := curve_transfer s.f s.f_ne_zero s.f_generate 3 (by decide) hd
        (by simpa only [s.deg_lineDiv, Curve.g, Nat.cast_min, Nat.cast_ofNat] using
          four_component hc s hs hline) ε hε
      refine ⟨C, fun x y hx hcoords _ hy ↦ ?_⟩
      obtain ⟨P, hP⟩ := s.exists_lift (by simpa only [hp] using hy)
      exact hC P x hx fun i ↦ by
        simpa only [Function.comp_apply, div_eq_inv_mul] using (congrFun hP i).trans (hcoords i)
  -- One constant bounds the finite family and the estimate off the exceptional set.
  choose C hC using hcomponent
  let : Finite (bad (1 + ε)) := hD.finite.to_subtype
  obtain ⟨B, hB⟩ := ((Set.finite_range C).insert (Real.exp (A * cost 1 E))).bddAbove
  refine ⟨B, fun x hx hsub ↦ ?_⟩
  obtain ⟨y, hy, hcoords, hlines⟩ := Arithmetic.exists_fourTerm_chart x hx hsub
  have hpow : 0 ≤ (weightedRadical 0 x : ℝ) ^ (1 + ε) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hex : y ∈ exceptional (1 + ε)
  · obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.mp hex
    let q : bad (1 + ε) := ⟨p, hp⟩
    exact (hC q x y hx hcoords hlines hyp).trans
      (mul_le_mul_of_nonneg_right (hB (Set.mem_insert_of_mem _ (Set.mem_range_self q))) hpow)
  · -- Away from the exceptional locus, the weighted radical dominates the ordinary radical.
    obtain ⟨hmem, hheight, hrad⟩ := Arithmetic.fourTerm_chart_weights x
      (fun i ↦ hx.1 i (Finset.mem_univ _)) hx.2.2 y hcoords
    have hle := radical_le_weightedRadical x hx 0
    have hradpos : 0 < radical (∏ i, (x i).natAbs) := Nat.pos_of_ne_zero radical_ne_zero
    have hpos : (0 : ℝ) < weightedRadical 0 x := Nat.cast_pos.mpr (hradpos.trans_le hle)
    have hlograd : rad E (coords y) ≤ Real.log (weightedRadical 0 x) :=
      hrad.trans (Real.log_le_log (Nat.cast_pos.mpr hradpos) (Nat.cast_le.mpr hle))
    have hlog := (hA E y hy hex hmem).trans
      (add_le_add (mul_le_mul_of_nonneg_left hlograd (zero_le_one.trans hc.le)) le_rfl)
    rw [hheight] at hlog
    apply (Real.le_exp_of_log_le hlog).trans
    rw [add_comm, Real.exp_add, mul_comm (1 + ε), ← Real.rpow_def_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (hB (Set.mem_insert _ _)) hpow

end AbcDConjecture.Extended
