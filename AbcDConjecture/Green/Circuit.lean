/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Green.Field.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import AbcDConjecture.Green.AnalyticMinor
import AbcDConjecture.Green.Balance
import AbcDConjecture.Green.Cofactors
import AbcDConjecture.Green.DivisorBound
import AbcDConjecture.Green.Field.Derivation
import AbcDConjecture.Green.Height
import AbcDConjecture.Green.Pullback
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Excluding meromorphic circuits of large powers

The strict inequality compares the truncated Wronskian order with the contribution of
all coordinates to the meromorphic projective characteristic.
-/

public section

open Asymptotics Filter MeasureTheory MeromorphicOn.GermRing Real Set ValueDistribution
open scoped BigOperators

namespace AbcDConjecture.Green

/-- A normalized minimal relation of at least three scalar multiples of `d`th powers is
impossible when `d` exceeds the product of the number of terms and the highest jet order. -/
theorem no_power_circuit {m d : ℕ} (hm : 2 ≤ m) (hd : (m + 1) * (m - 1) < d)
    (y : Fin (m + 1) → Mero) (hy : ∀ i, y i ≠ 0)
    (hpow : ∀ i, ∃ (c : ℂ) (u : Mero), c ≠ 0 ∧ y i = algebraMap ℂ Mero c * u ^ d)
    (hsum : ∑ i, y i = 0) (hlast : y (Fin.last m) = 1)
    (hind : LinearIndependent ℂ (fun j : Fin m ↦ y j.castSucc)) : False := by
  let x (i : Fin (m + 1)) := expPullback (y i)
  let l := Fin.last m
  have hx (i) : x i ≠ 0 := (map_ne_zero_iff expPullback expPullback.injective).2 (hy i)
  have hxsum : ∑ i, x i = 0 := by rw [← map_zero expPullback, ← hsum, map_sum]
  have hxl : x l = 1 := by simp [x, l, hlast]
  have hxpow (i) : ∃ (c : ℂ) (u : Mero), c ≠ 0 ∧ x i = algebraMap ℂ Mero c * u ^ d := by
    obtain ⟨c, u, hc, hu⟩ := hpow i
    exact ⟨c, expPullback u, hc, by simp [x, hu]⟩
  have hxlind : LinearIndependent ℂ (fun i : Fin m ↦ x (l.succAbove i)) := by
    simpa only [l, Fin.succAbove_last, x, Function.comp_def, AlgHom.toLinearMap_apply] using
      hind.map' expPullback.toLinearMap (LinearMap.ker_eq_bot.mpr expPullback.injective)
  let C := normMinor meroDeriv x
  let D := C l
  have hD : D ≠ 0 := normMinor_ne_zero_of_linearIndependent meroDeriv hxsum hx
    (fun a ha ↦ (meroDeriv_eq_zero_iff a).mp ha) hxlind l
  have hmul (i) : C i = x i * D := by
    have h := normMinor_div_eq meroDeriv hxsum i l
    rw [hxl, div_one, div_eq_iff (hx i)] at h
    exact h.trans (mul_comm _ _)
  let Y (i) := out (x i)
  let G (i) := out (C i)
  let H := curveHeight Y
  have hYm (i) : Meromorphic (Y i) := meromorphic_out _
  have hGm (i) : Meromorphic (G i) := meromorphic_out _
  have hDm : Meromorphic (out D) := meromorphic_out _
  have hDn : ∀ᶠ z in codiscrete ℂ, out D z ≠ 0 :=
    (meromorphicOn_out D).eventually_codiscreteWithin_apply_ne_zero
      (fun z hz ↦ orderAt_ne_top isPreconnected_univ nontrivial_univ hD hz)
  have hYl : Y l =ᶠ[codiscrete ℂ] 1 := by
    change out (x l) =ᶠ[codiscreteWithin univ] 1
    rw [hxl]
    exact out_one
  have hG (i) : G i =ᶠ[codiscrete ℂ] Y i * out D := by
    change out (C i) =ᶠ[codiscreteWithin univ] out (x i) * out D
    rw [hmul i]
    exact out_mul _ _
  have hBounds {r : ℝ} (hr : 1 ≤ r) := curveHeight_bounds hYm hGm hDm hDn l hYl hG hr
  obtain ⟨j, hj⟩ := exists_notMem_range_algebraMap_of_linearIndependent hind
    (by rw [Fintype.card_fin]; omega : 1 < Fintype.card (Fin m))
  have hGrowth (c : ℝ) : ∀ᶠ r in atTop, c * log r ≤ H r := by
    filter_upwards [eventually_mul_log_le_characteristic_out_expPullback hj c,
      eventually_ge_atTop (1 : ℝ)] with r hr hr₁
    exact hr.trans ((hBounds hr₁).1 j.castSucc)
  apply false_of_logCounting_balance (q := m + 1) (m := m) (d := d) hd
    (H := H) (E := fun i ↦ proximity (G i) ⊤)
    (A := fun i ↦ MeromorphicOn.divisor (Y i) univ + poleEnvelope Y)
    (B := poleEnvelope Y - MeromorphicOn.divisor (out D) univ)
    (C₀ := -log ‖meromorphicTrailingCoeffAt (out D) 0‖)
    (C := fun i ↦ -log ‖meromorphicTrailingCoeffAt (Y i) 0‖) _ _ _ _ hGrowth
  · filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono inf_le_right] with r hr
    simpa only [sub_eq_add_neg] using (hBounds hr).2.2
  · exact normMinor_divisor_bound x hx hxpow hxsum hxl hD
  · intro i
    filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono inf_le_right] with r hr
    simpa only [sub_eq_add_neg] using (hBounds hr).2.1 i
  · intro i
    exact isBigO_proximity_normMinor x i (fun j _ hr ↦ (hBounds hr).1 j)

end AbcDConjecture.Green
