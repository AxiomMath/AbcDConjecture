/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Irreducible.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Prime.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Tactic.FinCases

/-! # Span of the coordinate functions on the four-term plane -/

public section

open AbcDConjecture.Vojta.Unbounded.Four
open AbcDConjecture.Transcendence (qbar)

namespace AbcDConjecture.Plane

open MvPolynomial

private theorem coordinate_span_of_eval (s : Curve)
    (hker : ∀ p : Poly, aeval s.χ p = 0 → s.poly ∣ p) :
    (∃ i j, Nonconstant qbar (s.f i / s.f j)) ∧
      (1 < s.m → Module.finrank qbar (Submodule.span qbar (Set.range s.f)) = 3) := by
  constructor
  · by_contra h
    have hconst (i : Fin 2) : ∃ a : qbar, algebraMap qbar s.Fn a = s.χ i := by
      have hi : s.f i.succ.castSucc / s.f 0 = s.χ i := by
        fin_cases i <;> simp [Curve.f, coords]
      by_contra hc
      apply h
      exact ⟨i.succ.castSucc, 0, hi.symm ▸ hc⟩
    obtain ⟨a, ha⟩ := hconst 0
    obtain ⟨b, hb⟩ := hconst 1
    obtain ⟨q, hq⟩ := hker (X 0 - C a) (by simp [ha])
    obtain ⟨r, hr⟩ := hker (X 1 - C b) (by simp [hb])
    have hne : (X 0 - C a : Poly) ≠ 0 := by
      intro hz
      have he := congrArg (eval fun _ : Fin 2 ↦ a + 1) hz
      simp at he
    have hqne : q ≠ 0 := fun hz ↦ hne (by simp [hq, hz])
    have hm : 0 < s.poly.totalDegree := by
      apply Nat.pos_of_ne_zero
      intro hz
      have hp := totalDegree_eq_zero_iff_eq_C.mp hz
      have hc : s.poly.coeff 0 ≠ 0 := fun he ↦ s.valid.irr.ne_zero (by rw [hp, he, map_zero])
      apply s.valid.irr.not_isUnit
      rw [hp]
      exact (isUnit_iff_ne_zero.mpr hc).map C
    have hdeg : (X 0 - C a : Poly).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by simp)
    rw [hq, totalDegree_mul_of_isDomain s.valid.irr.ne_zero hqne] at hdeg
    have hqC : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
    -- Evaluate the two divisibilities at a point on the first line but not the second.
    let z : Fin 2 → qbar := ![a, b + 1]
    have hpz : eval z s.poly = 0 := by
      have he := congrArg (eval z) hq
      have hc : q.coeff 0 ≠ 0 := fun hz ↦ hqne (by rw [hqC, hz, map_zero])
      have hqz : eval z q = q.coeff 0 :=
        (congrArg (eval z) hqC).trans (eval_C _)
      rw [map_mul, hqz] at he
      have hz : eval z s.poly * q.coeff 0 = 0 := by simpa [z] using he.symm
      exact (mul_eq_zero.mp hz).resolve_right hc
    have he := congrArg (eval z) hr
    simp [z, hpz] at he
  · intro hm
    let v : Fin 3 → s.Fn := s.f ∘ Fin.castSucc
    have hspan : Submodule.span qbar (Set.range s.f) = Submodule.span qbar (Set.range v) := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        apply Fin.lastCases (motive := fun i ↦ s.f i ∈ Submodule.span qbar (Set.range v))
        · have hmem (j : Fin 3) : v j ∈ Submodule.span qbar (Set.range v) :=
            Submodule.subset_span ⟨j, rfl⟩
          exact sub_mem (sub_mem (neg_mem (hmem 0)) (hmem 1)) (hmem 2)
        · exact fun j ↦ Submodule.subset_span ⟨j, rfl⟩
      · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
    have hv : LinearIndependent qbar v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      let p : Poly := C (g 0) + C (g 1) * X 0 + C (g 2) * X 1
      have he : aeval s.χ p = 0 := by
        simpa [p, v, Curve.f, coords, Fin.sum_univ_three, Algebra.smul_def] using hg
      have hdeg : p.totalDegree ≤ 1 := by
        have hmul (a : qbar) (i : Fin 2) : (C a * X i).totalDegree ≤ 1 :=
          (totalDegree_mul _ _).trans (by simp)
        exact (totalDegree_add _ _).trans (max_le
          ((totalDegree_add _ _).trans (max_le (by simp) (hmul _ _))) (hmul _ _))
      have hz : p = 0 := by
        by_contra hp
        exact (not_le_of_gt hm) ((totalDegree_le_of_dvd_of_isDomain (hker p he) hp).trans hdeg)
      have hval (x : Fin 2 → qbar) : g 0 + g 1 * x 0 + g 2 * x 1 = 0 := by
        simpa [p] using congrArg (eval x) hz
      have h0 : g 0 = 0 := by simpa using hval ![0, 0]
      intro i
      fin_cases i
      · exact h0
      · simpa [h0] using hval ![1, 0]
      · simpa [h0] using hval ![0, 1]
    rw [hspan, finrank_span_eq_card hv, Fintype.card_fin]

/-- The generic coordinates are projectively nonconstant, and span the whole plane
when there is no further linear equation. -/
theorem coordinate_span (s : Curve) :
    (∃ i j, Nonconstant qbar (s.f i / s.f j)) ∧
      (1 < s.m → Module.finrank qbar (Submodule.span qbar (Set.range s.f)) = 3) := by
  apply coordinate_span_of_eval s
  intro p hp
  have hinj := IsFractionRing.injective s.CoordRing s.Fn
  change aeval (algebraMap s.CoordRing s.Fn ∘ fun i ↦ Ideal.Quotient.mk s.ideal (X i)) p = 0 at hp
  rw [aeval_algebraMap_eq_zero_iff_of_injective s.Fn hinj, ← mkₐ_eq_aeval s.ideal] at hp
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp)

end AbcDConjecture.Plane
