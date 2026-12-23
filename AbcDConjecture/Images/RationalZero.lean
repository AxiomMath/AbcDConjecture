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
import AbcDConjecture.Images.ForcedImage
import AbcDConjecture.Images.IntegralChart

/-! # §6 Remark 6.2: strict necessity on genus-zero curves over the rationals -/

namespace AbcDConjecture.Images

open Transcendence (qbar)
open Transcendence.Arith (projectiveHeight)
open Vojta.Unbounded.Four

/-- §6 Remark 6.2, genus zero: a closed exception for the estimate over `ℚ` alone contains
any genus-zero curve with infinitely many rational points and `m > c (r - 2)`. -/
public theorem rational_zero {c : ℝ} (hc : 1 < c) {Z : Set (Fin 2 → qbar)} (hZ : Closed Z)
    (hest : ∃ A : ℝ, ∀ x, U x → x ∉ Z → (∀ i, coords x i ∈ (⊥ : IntermediateField ℚ qbar)) →
      projectiveHeight (coords x) ≤ c * rad (⊥ : IntermediateField ℚ qbar) (coords x) + A)
    (s : Curve) (hg : s.g = 0) (hs : c * ((s.r : ℝ) - 2) < (s.m : ℝ))
    (hinf : {x ∈ locus s.poly | ∀ i, coords x i ∈ (⊥ : IntermediateField ℚ qbar)}.Infinite) :
    locus s.poly ⊆ Z := by
  obtain ⟨x, hrel, hid, hdeg, hr⟩ := exists_integral_chart s hg hinf
  apply forced_image (zero_le_one.trans hc.le) hZ hest s x hrel hid
  simpa only [hdeg, hr] using hs

end AbcDConjecture.Images
