/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.FirstOrderTest
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import AbcDConjecture.Transcendence.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorTheory
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Equivalence
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.FunctionFieldWitness
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Origin
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.SourceModels
import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CoordinateRing
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CurveField
import AbcDConjecture.Vojta.Unbounded.Four.Plane.Degree
import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card

/-!
# Correctness of the low-genus test

A witness of the correct plane degree identifies its ambient function field with the
normalization, transporting genus and marks. Conversely, moving the normalization's
line divisor to a multiple of a point gives sections for a suitable source model.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.LowGenus

open AbcDConjecture.Transcendence (qbar)
open scoped BigOperators

private lemma coord_ratio {E : Type} [Field E] {f : Fin 4 → E} (hne : f 0 ≠ 0)
    (hsum : ∑ i, f i = 0) : coords (ratios f) = fun i ↦ f i / f 0 := by
  simp only [Fin.sum_univ_four] at hsum
  funext i
  fin_cases i
  · exact (div_self hne).symm
  · rfl
  · rfl
  · change -1 - f 1 / f 0 - f 2 / f 0 = f 3 / f 0
    rw [← div_self hne, ← neg_div, ← sub_div, ← sub_div]
    congr 1
    linear_combination -hsum

private lemma marks_equiv {k F G : Type*} [Field k] [Field F] [Field G]
    [Algebra k F] [Algebra k G] (e : G ≃ₐ[k] F) (f : Fin 4 → G) :
    (marks k f).ncard = (marks k (e ∘ f)).ncard := by
  change _ = (placeEquiv e ⁻¹' marks k f).ncard
  rw [← Set.ncard_image_of_injective (placeEquiv e ⁻¹' marks k f) (placeEquiv e).injective,
    Set.image_preimage_eq _ (placeEquiv e).surjective]

private lemma taut (s : Curve) : Witness (lineDiv qbar s.f) s.r s.poly s.f where
  ne := s.f_ne_zero
  line := rfl
  sum := by simp [Fin.sum_univ_four, Curve.f, coords]
  eqn := by
    have e : ratios s.f = s.χ := by
      funext i
      fin_cases i <;> simp [ratios, Curve.f, coords]
    rw [e, s.aeval_poly]
  count := rfl

private lemma from_witness {F : Type} [Field F] [Algebra qbar F] [IsCurve qbar F]
    [DivisorTheory.{0, 0} qbar] (s : Curve)
    {D : Divisor qbar F} (hd : deg D = s.m) {r : ℕ} {f : Fin 4 → F}
    (h : Witness D r s.poly f) : s.g = genus qbar F ∧ s.r = r := by
  have hw := h.shift (h.ne 0)
  rw [← coord_ratio (h.ne 0) h.sum] at hw
  obtain ⟨e, he⟩ := s.exists_equiv h.eqn (by rw [hw.line, map_add, deg_divs, zero_add, hd])
  refine ⟨genus_eq_of_equiv e, ?_⟩
  have hmap : e ∘ s.f = coords (ratios f) := by
    rw [← he]
    exact funext (map_coords e s.χ)
  rw [Curve.r, marks_equiv e, hmap, hw.count]

/-- The first-order test detects the normalization genus, when it is zero or one, and the
number of marked places on the normalization. -/
public theorem test_iff (s : Curve) (g r : ℕ) :
    test g s.m r s.poly ↔ g ≤ 1 ∧ s.g = g ∧ s.r = r := by
  let : FunctionFieldTheory.{0, 0} qbar := functionFieldTheory qbar
  constructor
  · rintro ⟨a, b, hsrc, h⟩
    obtain ⟨E, _, _, _, O, ⟨M⟩⟩ := hsrc.realize
    obtain ⟨f, hf⟩ := M.exists_witness_iff.mpr h
    obtain ⟨hg, hr⟩ := from_witness s (deg_single O (s.m : ℤ)) hf
    refine ⟨?_, hg.trans M.genus_eq, hr⟩
    rcases hsrc with h0 | ⟨h1, _⟩ <;> omega
  · rintro ⟨hlow, hg, rfl⟩
    obtain ⟨O, x, ne, eq⟩ := move_to_point (hg.trans_le hlow) s.m_pos s.deg_lineDiv
    obtain ⟨a, b, ⟨M⟩⟩ := exists_model hlow hg O
    have w := (taut s).shift ne
    rw [eq] at w
    exact ⟨a, b, M.source, M.exists_witness_iff.mp ⟨_, w⟩⟩

end AbcDConjecture.Vojta.Unbounded.Four.LowGenus
