/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
public import AbcDConjecture.Transcendence.Arith.Galois
public import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import AbcDConjecture.Images.OpenHeight
import AbcDConjecture.Images.RadicalUpper
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CoordinateRing
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.LinearCombination

/-! # §6 Remark 6.2: strict necessity on genus-one curves over the rationals -/

namespace AbcDConjecture.Images

open Transcendence (qbar)
open Transcendence.Arith (projectiveHeight)
open Vojta.Unbounded.Four

/-- §6 Remark 6.2, genus one: a closed exception for the estimate over `ℚ` alone contains
any genus-one curve with infinitely many rational points and `m > c r`. -/
public theorem rational_one {c : ℝ} (hc : 1 < c) {Z : Set (Fin 2 → qbar)} (hZ : Closed Z)
    (hest : ∃ A : ℝ, ∀ x, U x → x ∉ Z → (∀ i, coords x i ∈ (⊥ : IntermediateField ℚ qbar)) →
      projectiveHeight (coords x) ≤ c * rad (⊥ : IntermediateField ℚ qbar) (coords x) + A)
    (s : Curve) (_hg : s.g = 1) (hs : c * s.r < (s.m : ℝ))
    (hinf : {x ∈ locus s.poly | ∀ i, coords x i ∈ (⊥ : IntermediateField ℚ qbar)}.Infinite) :
    locus s.poly ⊆ Z := by
  have hc' : 0 < c := zero_lt_one.trans hc
  have hm : (0 : ℝ) < s.m := by exact_mod_cast s.m_pos
  have hr : 0 ≤ (s.r : ℝ) := Nat.cast_nonneg _
  have gap : (s.r : ℝ) / s.m < 1 / c := by
    rw [lt_div_iff₀ hc', mul_comm, ← mul_div_assoc, div_lt_one hm]
    exact hs
  obtain ⟨a, ha, hac⟩ := exists_between gap
  have ha' := (div_nonneg hr hm.le).trans_lt ha
  have has := (div_lt_iff₀ hm).mp ha
  have hac' : 0 < 1 - c * a := by
    rw [sub_pos, mul_comm]
    exact (lt_div_iff₀ hc').mp hac
  obtain ⟨B, hB⟩ := radical_upper ⊥ s ha' has
  obtain ⟨A, hA⟩ := hest
  by_contra hproper
  obtain ⟨x, hx, hxZ, hrat, hh⟩ := exists_large_height_off_closed ⊥ s hinf hZ hproper
    ((c * B + A) / (1 - c * a))
  have hbig := (div_lt_iff₀ hac').mp hh
  have hsmall := hA x hx.1 hxZ hrat
  have hrad := hB x hx hrat
  linarith only [hbig, hsmall, mul_le_mul_of_nonneg_left hrad hc'.le]

end AbcDConjecture.Images
