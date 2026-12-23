/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkCount
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.CurveField
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.Shear
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Preorder.Finsupp
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CoordinateRing
import AbcDConjecture.Vojta.Unbounded.Four.Plane.Projection
import Mathlib.Data.Finsupp.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Ring.Basic

/-!
# Plane degree via pole divisors

A generic projection has pole divisor equal to the line divisor. Its degree is therefore
both the field degree over a generic projected coordinate and the total degree of the plane
equation. A tuple satisfying the equation and this degree condition recovers the plane
curve's function field up to an isomorphism preserving the coordinates.
-/

public section

namespace AbcDConjecture.Vojta.Unbounded.Four.Curve

open AbcDConjecture.Transcendence (qbar)
open Filter

variable {F : Type} [Field F] [Algebra qbar F] [IsCurve qbar F]

section Poles

variable [FinitenessOfSupport.{0, 0} qbar]

private lemma poles_sub (x y : F) :
    poles (k := qbar) (x - y) ≤ poles (k := qbar) x ⊔ poles (k := qbar) y := by
  simpa only [sub_eq_add_neg, poles_neg] using poles_add_le (k := qbar) x (-y)

private lemma poles_const_mul_le (a : qbar) (x : F) :
    poles (k := qbar) (algebraMap qbar F a * x) ≤ poles (k := qbar) x := by
  simpa using poles_mul_le (k := qbar) (algebraMap qbar F a) x

variable (x : Fin 2 → F)

/-- The line divisor on the affine chart is the supremum of the two coordinate pole divisors. -/
lemma lineDiv_coords : lineDiv qbar (coords x) = poles (x 0) ⊔ poles (x 1) := by
  have hp : 0 ≤ poles (k := qbar) (x 0) ⊔ poles (k := qbar) (x 1) :=
    (poles_nonneg _).trans le_sup_left
  have hl : 0 ≤ lineDiv qbar (coords x) := by
    simpa [coords] using neg_divs_le_lineDiv (k := qbar) (coords x) 0
  apply le_antisymm
  · refine lineDiv_le_iff.mpr fun i ↦ (poles_le_iff hp).mp ?_
    fin_cases i
    · simpa [coords] using hp
    · exact le_sup_left
    · exact le_sup_right
    · exact (poles_sub (-1 - x 0) (x 1)).trans (sup_le
        ((poles_sub _ _).trans (sup_le (by simpa using hp) le_sup_left)) le_sup_right)
  · exact sup_le ((poles_le_iff hl).mpr (neg_divs_le_lineDiv (coords x) 1))
      ((poles_le_iff hl).mpr (neg_divs_le_lineDiv (coords x) 2))

private lemma poles_proj_le (a : qbar) :
    poles (k := qbar) (proj a x) ≤ lineDiv qbar (coords x) := by
  rw [lineDiv_coords]
  exact (poles_sub _ _).trans (sup_le le_sup_right ((poles_const_mul_le _ _).trans le_sup_left))

private lemma le_poles_proj {a b : qbar} (h : a ≠ b) :
    lineDiv qbar (coords x) ≤ poles (proj a x) ⊔ poles (proj b x) := by
  have h₀ : poles (k := qbar) (x 0) ≤
      poles (k := qbar) (proj a x) ⊔ poles (k := qbar) (proj b x) := by
    rw [← poles_C_mul (sub_ne_zero.mpr h.symm) (x 0),
      show algebraMap qbar F (b - a) * x 0 = proj a x - proj b x by
        rw [map_sub, proj, proj]; ring]
    exact poles_sub _ _
  rw [lineDiv_coords]
  refine sup_le h₀ ?_
  rw [show x 1 = proj a x + algebraMap qbar F a * x 0 from (sub_add_cancel ..).symm]
  exact (poles_add_le _ _).trans (sup_le le_sup_left ((poles_const_mul_le _ _).trans h₀))

/-- For all but finitely many slopes, projecting preserves the line divisor as a pole divisor. -/
lemma generic_poles : ∀ᶠ a : qbar in cofinite, poles (proj a x) = lineDiv qbar (coords x) := by
  have h : ∀ᶠ a : qbar in cofinite, ∀ P ∈ (lineDiv qbar (coords x)).support,
      lineDiv qbar (coords x) P ≤ poles (k := qbar) (proj a x) P := by
    rw [Finset.eventually_all]
    intro P _
    rw [eventually_cofinite]
    refine Set.Subsingleton.finite fun a ha b hb ↦ ?_
    by_contra hab
    have := le_poles_proj x hab P
    rw [Finsupp.sup_apply] at this
    exact (max_lt (not_le.mp ha) (not_le.mp hb)).not_ge this
  filter_upwards [h] with a ha
  refine le_antisymm (poles_proj_le x a) fun P ↦ ?_
  by_cases hP : P ∈ (lineDiv qbar (coords x)).support
  · exact ha P hP
  rw [Finsupp.notMem_support_iff.mp hP]
  exact poles_nonneg _ P

end Poles

variable [DivisorTheory.{0, 0} qbar] (s : Curve)

/-- The line divisor of the four homogeneous coordinates has degree equal to the plane degree. -/
lemma deg_lineDiv : deg (lineDiv qbar s.f) = s.m := by
  obtain ⟨a, hp, hd⟩ := ((generic_poles s.χ).and s.generic_shear_degree).exists
  have hn := nonconstant_iff_transcendental.mpr (transcendental_proj hd)
  rw [f, ← hp, deg_poles, hn.fdeg_eq, finrank_proj hd]

/-- A tuple satisfying the plane equation with the correct line-divisor degree identifies its
ambient curve field with the plane function field. -/
lemma exists_equiv {x : Fin 2 → F} (he : MvPolynomial.aeval x s.poly = 0)
    (hd : deg (lineDiv qbar (coords x)) = s.m) :
    ∃ e : s.Fn ≃ₐ[qbar] F, e ∘ s.χ = x := by
  obtain ⟨a, hp, ha⟩ := ((generic_poles x).and s.generic_shear_degree).exists
  rw [← hp, deg_poles, Nat.cast_inj] at hd
  have hn : Nonconstant qbar (proj a x) := fdeg_pos_iff.mp (hd.symm ▸ s.m_pos)
  exact equiv_proj ha hn.transcendental he (hn.fdeg_eq.symm.trans hd)

end AbcDConjecture.Vojta.Unbounded.Four.Curve
