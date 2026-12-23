/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import AbcDConjecture.Extended.Weights
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import AbcDConjecture.Arithmetic.RationalWeights
import AbcDConjecture.Extended.Layers.Charge
import AbcDConjecture.Extended.Layers.Count
import AbcDConjecture.Extended.Layers.Degrees
import AbcDConjecture.Extended.Layers.OneLayer
import AbcDConjecture.Extended.Layers.OrderLayer
import AbcDConjecture.Transcendence.Arith.AlgHeight.Basic
import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
import AbcDConjecture.Vojta.Unbounded.RadicalProperties
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.Basic

/-! # Curve layers in Theorems 2 and 7.1 -/

namespace AbcDConjecture.Extended

open Transcendence (qbar)
open Transcendence.Arith Filter
open Vojta.Unbounded Vojta.Unbounded.Four

private lemma projectiveHeight_primitive_ratios {n : ℕ} (a : Fin (n + 1) → ℤ)
    (ha : IsPrimitiveRelation Finset.univ a) :
    projectiveHeight (fun i ↦ algebraMap ℚ qbar ((a i : ℚ) / (a 0 : ℚ))) =
      Real.log (Finset.univ.sup (fun i ↦ (a i).natAbs) : ℕ) := by
  have hzero : (a 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ha.1 0 (Finset.mem_univ _))
  simp_rw [div_eq_inv_mul]
  rw [projectiveHeight_map, ← tupleHeight_eq]
  change tupleHeight ((a 0 : ℚ)⁻¹ • (fun i ↦ (a i : ℚ))) = _
  rw [tupleHeight_smul _ (inv_ne_zero hzero)]
  exact tupleHeight_intCast_eq_log_sup_natAbs a ha.2.2

private lemma weightedRadical_pos {n : ℕ} (b : ℕ) (a : Fin (n + 1) → ℤ) :
    0 < weightedRadical b a := by
  rw [weightedRadical]
  exact Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

/-- The layer step of Theorems 2 and 7.1 transfers the curve degree inequality to one
height constant for all primitive rational specializations of the generating coordinates. -/
public theorem curve_transfer {F : Type} [Field F]
    [Algebra qbar F] [IsCurve qbar F] {n : ℕ} (x : Fin (n + 1) → F) (hx : ∀ i, x i ≠ 0)
    (hgen : IntermediateField.adjoin qbar (Set.range x) = ⊤) (T : ℕ) (hT : 0 < T)
    (hm : 0 < deg (lineDiv qbar x))
    (hslope : deg (lineDiv qbar x) ≤ (T : ℤ) * (2 * (genus qbar F : ℤ) - 2) +
      ∑ᶠ P : Place qbar F, ((min T (weight (fun i ↦ P.ord (x i))) : ℕ) : ℤ))
    (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, ∀ (Q : Place qbar F) (a : Fin (n + 1) → ℤ),
      IsPrimitiveRelation Finset.univ a →
      (∀ i, Q.res (x i) = algebraMap ℚ qbar ((a i : ℚ) / (a 0 : ℚ))) →
      ((Finset.univ.sup (fun i ↦ (a i).natAbs) : ℕ) : ℝ) ≤
        C * (weightedRadical 0 a : ℝ) ^ (1 + ε) := by
  classical
  let r : ℝ := 1 + ε
  let δ : ℝ := ε / (r * T)
  let S (j : Fin T) := orderLayer (k := qbar) x j.val
  let m : ℝ := deg (lineDiv qbar x)
  let κ : ℝ := 2 * (genus qbar F : ℝ) - 2
  let slope (j : Fin T) := (κ + (S j).card) / m - δ
  let h (Q : Place qbar F) := projectiveHeight (Q.res ∘ x)
  have hr : 0 < r := add_pos zero_lt_one hε
  have hTr : 0 < (T : ℝ) := by exact_mod_cast hT
  have hδ : 0 < δ := div_pos hε (mul_pos hr hTr)
  have hm' : 0 < m := by
    dsimp [m]
    exact_mod_cast hm
  -- The geometric slope loses exactly `T * δ` when the layer inequalities are summed.
  have hnum : m ≤ (T : ℝ) * κ + ∑ j : Fin T, ((S j).card : ℝ) := by
    simp only [Nat.cast_min, ← layer_degrees (k := qbar) x T] at hslope
    dsimp [m, κ, S]
    exact_mod_cast hslope
  have herror : 1 - (T : ℝ) * δ = 1 / r := by
    dsimp [δ]
    field_simp [hr.ne', hTr.ne']
    dsimp [r]
    ring1
  have hs : 1 / r ≤ ∑ j, slope j := by
    calc
      1 / r = 1 - (T : ℝ) * δ := herror.symm
      _ ≤ ((T : ℝ) * κ + ∑ j : Fin T, ((S j).card : ℝ)) / m - (T : ℝ) * δ := by
        exact sub_le_sub_right ((le_div_iff₀ hm').mpr (by simpa using hnum)) _
      _ = ∑ j, slope j := by
        simp [slope, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
          nsmul_eq_mul]
  have hlayers (j : Fin T) : ∃ C : ℝ, ∀ᶠ Q : Place qbar F in cofinite,
      (∀ i, Q.res (x i) ∈ (⊥ : IntermediateField ℚ qbar)) →
        slope j * h Q ≤ layerCount (S j) Q + C :=
    one_layer x hx hgen hm (S j) δ hδ
  choose C hC using hlayers
  obtain ⟨Cr, hCr⟩ := layer_charge x hx hgen T
  let good (Q : Place qbar F) : Prop := ∀ a : Fin (n + 1) → ℤ,
    IsPrimitiveRelation Finset.univ a →
    (∀ i, Q.res (x i) = algebraMap ℚ qbar ((a i : ℚ) / (a 0 : ℚ))) →
      h Q / r ≤ Real.log (weightedRadical 0 a : ℝ) + (Cr + ∑ j, C j)
  have hgood : ∀ᶠ Q in cofinite, good Q := by
    filter_upwards [eventually_all.mpr hC, hCr] with Q hQ hcharge
    intro a ha hres
    have hrat (i : Fin (n + 1)) : Q.res (x i) ∈ (⊥ : IntermediateField ℚ qbar) := by
      rw [hres i]
      exact IntermediateField.algebraMap_mem _ _
    calc
      h Q / r = (1 / r) * h Q := by rw [one_div, div_eq_mul_inv, mul_comm]
      _ ≤ (∑ j, slope j) * h Q := mul_le_mul_of_nonneg_right hs (projectiveHeight_nonneg _)
      _ = ∑ j, slope j * h Q := Finset.sum_mul ..
      _ ≤ ∑ j, (layerCount (S j) Q + C j) := Finset.sum_le_sum fun j _ ↦ hQ j hrat
      _ = (∑ j, layerCount (S j) Q) + ∑ j, C j := Finset.sum_add_distrib
      _ ≤ Real.log (weightedRadical 0 a : ℝ) + (Cr + ∑ j, C j) := by
        rw [← add_assoc]
        exact add_le_add (hcharge a ha hres) le_rfl
  -- On the finite exceptional set, the residue height depends only on the place.
  have hfinite := eventually_cofinite.mp hgood
  obtain ⟨B, hB⟩ := (hfinite.image (fun Q ↦ h Q / r)).bddAbove
  let A := max (Cr + ∑ j, C j) B
  refine ⟨Real.exp (r * A), fun Q a ha hres ↦ ?_⟩
  let H : ℝ := (Finset.univ.sup (fun i ↦ (a i).natAbs) : ℕ)
  have hH : 1 ≤ H := by
    have h0 := Int.natAbs_pos.mpr (ha.1 0 (Finset.mem_univ _))
    dsimp [H]
    exact_mod_cast (show 1 ≤ Finset.univ.sup (fun i ↦ (a i).natAbs) from
      h0.trans_le (Finset.le_sup (f := fun i ↦ (a i).natAbs) (Finset.mem_univ 0)))
  have hR : 0 < (weightedRadical 0 a : ℝ) := by exact_mod_cast weightedRadical_pos 0 a
  have hh : h Q = Real.log H := by
    change projectiveHeight (Q.res ∘ x) = Real.log H
    rw [show Q.res ∘ x = _ from funext hres, projectiveHeight_primitive_ratios a ha]
  have hlog : h Q / r ≤ Real.log (weightedRadical 0 a : ℝ) + A := by
    by_cases hQ : good Q
    · exact (hQ a ha hres).trans (add_le_add le_rfl (le_max_left _ _))
    · have hQB : h Q / r ≤ B := hB (Set.mem_image_of_mem _ hQ)
      have hRlog := Real.log_natCast_nonneg (weightedRadical 0 a)
      exact hQB.trans ((le_max_right _ _).trans (le_add_of_nonneg_left hRlog))
  rw [hh] at hlog
  change H ≤ _
  calc
    H = Real.exp (Real.log H) := (Real.exp_log (zero_lt_one.trans_le hH)).symm
    _ ≤ Real.exp (r * A + Real.log (weightedRadical 0 a : ℝ) * r) := by
      apply Real.exp_le_exp.mpr
      rw [mul_comm r A, ← add_mul, add_comm A]
      exact (div_le_iff₀ hr).mp hlog
    _ = _ := by rw [Real.exp_add, Real.rpow_def_of_pos hR]

end AbcDConjecture.Extended
