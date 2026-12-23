/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Span
import AbcDConjecture.Examples.Families
import AbcDConjecture.Examples.Identities
import AbcDConjecture.Geometry.CancellationLine
import AbcDConjecture.Geometry.FourTermPlane
import AbcDConjecture.Geometry.Plane.ImageDescent
import AbcDConjecture.Geometry.Plane.ImageField
import AbcDConjecture.Identities.RootCount
import AbcDConjecture.Transcendence.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring.RingNF

/-! # Geometry of the four-term conic -/

public section

namespace AbcDConjecture.Examples

open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Vojta.Unbounded.Four
open MvPolynomial (X)

noncomputable section

private def conicParam : Fin 4 → Polynomial qbar := conicTuple 1 Polynomial.X

private theorem conicParam_ne (i : Fin 4) : conicParam i ≠ 0 := by
  have h : (1 + Polynomial.X : Polynomial qbar) ≠ 0 := by
    intro he
    simpa using congrArg (Polynomial.eval (0 : qbar)) he
  fin_cases i <;> simp [conicParam, conicTuple, h]

private theorem conicParam_relation : IsNonconstantPolynomialRelation conicParam := by
  refine ⟨conicParam_ne, ?_, fun a ↦ ⟨0, by simp [conicParam, conicTuple]⟩, ?_⟩
  · exact (homogeneous_identities (1 : Polynomial qbar) Polynomial.X).2.2
  · rintro ⟨p, hp⟩
    obtain ⟨c, hc⟩ := hp 0
    have h0 : c * p.eval 0 = 1 := by
      simpa [conicParam, conicTuple] using (congrArg (Polynomial.eval (0 : qbar)) hc).symm
    have hp0 : p.eval 0 ≠ 0 := by
      intro hp0
      simp [hp0] at h0
    obtain ⟨d, hd⟩ := hp 2
    have h2 : d * p.eval 0 = 0 := by
      simpa [conicParam, conicTuple] using (congrArg (Polynomial.eval (0 : qbar)) hd).symm
    have hd0 : d = 0 := (mul_eq_zero.mp h2).resolve_right hp0
    exact conicParam_ne 2 (by simpa [hd0] using hd)

private theorem conicParam_degree : maxCoordinateDegree conicParam = 2 := by
  have hlin : (2 * Polynomial.X : Polynomial qbar).natDegree = 1 := by
    rw [← (map_ofNat (Polynomial.C : qbar →+* Polynomial qbar) 2),
      Polynomial.natDegree_C_mul (OfNat.ofNat_ne_zero 2), Polynomial.natDegree_X]
  have hquad : ((1 + Polynomial.X : Polynomial qbar) ^ 2).natDegree = 2 := by
    simpa only [add_comm, Polynomial.C_1] using Polynomial.natDegree_pow_X_add_C 2 (1 : qbar)
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp [conicParam, conicTuple, hlin, hquad]
  · have h : (conicParam 2).natDegree ≤ maxCoordinateDegree conicParam :=
      Finset.le_sup (f := fun i ↦ (conicParam i).natDegree) (Finset.mem_univ _)
    have h₂ : (conicParam 2).natDegree = 2 := by simp [conicParam, conicTuple]
    rwa [h₂] at h

private theorem conicParam_marks : geometricRootCount conicParam = 3 := by
  classical
  let : DecidableEq qbar := Classical.decEq _
  have hp : (∏ i, conicParam i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ conicParam_ne i
  have hr : (∏ i, conicParam i).roots.toFinset = {0, -1} := by
    ext a
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot,
      Finset.mem_insert, Finset.mem_singleton]
    have he (i : Fin 4) : (conicParam i).eval a = conicTuple 1 a i := by
      fin_cases i <;> simp [conicParam, conicTuple]
    rw [Polynomial.eval_prod]
    simp_rw [he]
    simpa [add_comm (1 : qbar) a, add_eq_zero_iff_eq_neg] using
      (coordinate_boundary (1 : qbar) a).2.2
  have hinfty : ∃ i, (conicParam i).natDegree < maxCoordinateDegree conicParam := by
    rw [conicParam_degree]
    exact ⟨0, by simp [conicParam, conicTuple]⟩
  simp only [geometricRootCount, ite_eq_left hinfty]
  have hcard : (∏ i, conicParam i).roots.toFinset.card = 2 := by rw [hr]; simp
  exact congrArg (· + 1) hcard

private def conicEquation : Poly := X 0 ^ 2 - 4 * X 1

private def conicChart : Fin 2 → Polynomial qbar := ![2 * Polynomial.X, Polynomial.X ^ 2]

/-- In the quotient by the conic equation, the first coordinate divided by two recovers
the polynomial parameter. -/
private theorem conicChart_kernel :
    RingHom.ker (MvPolynomial.aeval conicChart).toRingHom = Ideal.span {conicEquation} := by
  let I : Ideal Poly := Ideal.span {conicEquation}
  let m := Ideal.Quotient.mkₐ qbar I
  let a := algebraMap qbar (Poly ⧸ I)
  let c := a (2 : qbar)⁻¹
  have hc : c * 2 = 1 := by
    change a (2 : qbar)⁻¹ * a 2 = 1
    rw [← map_mul, inv_mul_cancel₀ (OfNat.ofNat_ne_zero 2 : (2 : qbar) ≠ 0), map_one]
  have hmem : conicEquation ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have hm : m conicEquation = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hrel : m (X 0) ^ 2 = 4 * m (X 1) := by
    simpa only [conicEquation, map_sub, map_pow, map_mul, map_ofNat, sub_eq_zero] using hm
  let lift : Polynomial qbar →ₐ[qbar] (Poly ⧸ I) := Polynomial.aeval (c * m (X 0))
  have hlift : lift.comp (MvPolynomial.aeval conicChart) = m := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    fin_cases i
    · change lift (2 * Polynomial.X) = m (X 0)
      simp only [lift, map_mul, map_ofNat, Polynomial.aeval_X]
      exact calc
        2 * (c * m (X 0)) = (c * 2) * m (X 0) := by ring
        _ = m (X 0) := by rw [hc, one_mul]
    · change lift (Polynomial.X ^ 2) = m (X 1)
      simp only [lift, map_pow, Polynomial.aeval_X]
      exact calc
        (c * m (X 0)) ^ 2 = c ^ 2 * m (X 0) ^ 2 := mul_pow c (m (X 0)) 2
        _ = c ^ 2 * (4 * m (X 1)) := by rw [hrel]
        _ = (c * 2) ^ 2 * m (X 1) := by ring
        _ = m (X 1) := by rw [hc, one_pow, one_mul]
  apply le_antisymm
  · intro p hp
    have hz : MvPolynomial.aeval conicChart p = 0 := RingHom.mem_ker.mp hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m p = 0
    rw [← hlift, AlgHom.comp_apply, hz, map_zero]
  · refine Ideal.span_le.mpr ?_
    intro p hp
    obtain rfl : p = conicEquation := Set.mem_singleton_iff.mp hp
    apply RingHom.mem_ker.mpr
    change MvPolynomial.aeval conicChart conicEquation = 0
    simp only [conicEquation, map_sub, map_pow, map_mul, map_ofNat, MvPolynomial.aeval_X]
    change (2 * Polynomial.X : Polynomial qbar) ^ 2 - 4 * Polynomial.X ^ 2 = 0
    ring

private theorem conicEquation_degree : conicEquation.totalDegree = 2 := by
  have h : (4 * X 1 : Poly).totalDegree ≤ 1 := by
    have hmul := MvPolynomial.totalDegree_mul (4 : Poly) (X 1)
    have h4 : (4 : Poly).totalDegree = 0 := by
      rw [← (map_ofNat (MvPolynomial.C : qbar →+* Poly) 4), MvPolynomial.totalDegree_C]
    simpa only [h4, MvPolynomial.totalDegree_X, zero_add] using hmul
  have hu := MvPolynomial.totalDegree_sub (X 0 ^ 2 : Poly) (4 * X 1)
  have hl := MvPolynomial.totalDegree_add conicEquation (4 * X 1)
  rw [MvPolynomial.totalDegree_X_pow] at hu
  change conicEquation.totalDegree ≤ _ at hu
  rw [conicEquation, sub_add_cancel, MvPolynomial.totalDegree_X_pow] at hl
  change 2 ≤ max conicEquation.totalDegree _ at hl
  omega

/-- The four-term conic in Remark 6.1 has genus zero, plane degree two, and three
boundary points. -/
theorem conic_invariants :
    ∃ s : Curve, s.ideal = Ideal.span {X 0 ^ 2 - 4 * X 1} ∧ s.g = 0 ∧ s.m = 2 ∧ s.r = 3 := by
  obtain ⟨s, hs, -⟩ := Plane.image_field conicParam conicParam_relation
  obtain ⟨hg, d, _, hdeg, hr⟩ := Plane.image_descent conicParam conicParam_relation s hs
  let f := IsScalarTower.toAlgHom qbar (Polynomial qbar) (RatFunc qbar)
  let y (i : Fin 2) := f (conicParam i.succ.castSucc) / f (conicParam 0)
  have hy : y = f ∘ conicChart := by
    funext i
    fin_cases i <;> simp [y, conicChart, conicParam, conicTuple, f]
  have hI : s.ideal = Ideal.span {conicEquation} := by
    change MvPolynomial.vanishingIdeal qbar {y} = s.ideal at hs
    rw [← hs]
    ext p
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, hy, ← conicChart_kernel, RingHom.mem_ker]
    change MvPolynomial.aeval (fun i ↦ f (conicChart i)) p = 0 ↔
      MvPolynomial.aeval conicChart p = 0
    rw [← MvPolynomial.comp_aeval_apply conicChart f p, ← map_zero f]
    exact (RatFunc.algebraMap_injective qbar).eq_iff
  have hne : conicEquation ≠ 0 := by
    intro hzero
    have hh := conicEquation_degree
    simp [hzero] at hh
  have hm : s.m = 2 := by
    have hassoc := Ideal.span_singleton_eq_span_singleton.mp hI
    rw [← conicEquation_degree]
    exact le_antisymm
      (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hassoc.dvd hne)
      (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hassoc.dvd' s.valid.irr.ne_zero)
  have hnc : ¬ fourTermCancellationLine s.poly := by
    intro hc
    have hdeg₁ : s.poly.totalDegree ≤ 1 := by
      rcases hc with h | h | h <;> rw [h] <;>
        exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
    change s.poly.totalDegree = 2 at hm
    omega
  have hlower := (fourTermPlane_logDegree_bounds_and_sharpness.1 s).2.2 hnc
  rw [hg, hm] at hlower
  rw [conicParam_degree, hm] at hdeg
  have hd : d = 1 := by omega
  rw [conicParam_marks, hd] at hr
  exact ⟨s, hI, hg, hm, by omega⟩

end

end AbcDConjecture.Examples
