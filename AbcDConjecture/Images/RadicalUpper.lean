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
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
public import Mathlib.NumberTheory.NumberField.Basic
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.DivisorHeight
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.HeightMachine
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.HeightProperties
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorTheory
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import AbcDConjecture.Vojta.Unbounded.Four.MarkCount
import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CoordinateRing
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CurveField
import AbcDConjecture.Vojta.Unbounded.Four.Plane.Degree
import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
import AbcDConjecture.Vojta.Unbounded.Four.Plane.Places
import AbcDConjecture.Vojta.Unbounded.Four.ReducedDivisor
import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
import AbcDConjecture.Vojta.Unbounded.RadicalExtension
import AbcDConjecture.Vojta.Unbounded.RamificationMean
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.Linarith.Frontend

/-! # Remark 6.2: an upper bound for the radical on a fixed curve -/

namespace AbcDConjecture.Images

open Transcendence (qbar)
open Transcendence.Arith (projectiveHeight)
open Vojta.Unbounded (charge charge_self radical radical_add_charge_le)
open Vojta.Unbounded.Four
open Filter

/-- The charge of a fixed extension bounds how much of the radical is lost upstairs. -/
private lemma rad_le_extension (E E' : IntermediateField ℚ qbar) [NumberField E] [NumberField E']
    (h : E ≤ E') : ∃ C : ℝ, ∀ (x : Fin 4 → qbar), (∀ i, x i ∈ E) → (∀ i, x i ≠ 0) →
      rad E x ≤ rad E' x + C := by
  let : Algebra E E' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  refine ⟨charge E E', fun x hE hx ↦ ?_⟩
  let y : Fin 4 → E := fun i ↦ ⟨x i, hE i⟩
  have hy (i : Fin 4) : y i ≠ 0 := fun e ↦ hx i (congrArg Subtype.val e)
  have hrad := radical_add_charge_le E E' hy
  rw [charge_self, add_zero] at hrad
  rw [rad_eq hE, rad_eq (fun i ↦ h (hE i))]
  exact hrad

/-- For Remark 6.2, any slope strictly above the ratio of the reduced boundary degree to the
plane degree bounds the radical from above, uniformly on the curve over a fixed number field. -/
public theorem radical_upper (E : IntermediateField ℚ qbar) [NumberField E] (s : Curve)
    {a : ℝ} (ha : 0 < a) (hdeg : (s.r : ℝ) < a * s.m) :
    ∃ B : ℝ, ∀ x ∈ locus s.poly, (∀ i, coords x i ∈ E) →
      rad E (coords x) ≤ a * projectiveHeight (coords x) + B := by
  classical
  let := functionFieldTheory.{0, 0} qbar
  let := heightMachine
  let S := (marks_finite (k := qbar) s.f).toFinset
  let D : Divisor qbar s.Fn := Finsupp.indicator S (fun _ _ ↦ (1 : ℤ))
  let L := lineDiv qbar s.f
  have hD : (deg D : ℝ) = s.r := by
    rw [show deg D = S.card from deg_indicator_one S]
    rw [Curve.r, Set.ncard_eq_toFinset_card _ (marks_finite (k := qbar) s.f)]
    simp [S]
  let y : Unit → s.Fn := fun _ ↦ 1
  have hcover : marks qbar s.f ⊆ marks qbar y ∪ D.support := by
    refine Set.Subset.trans ?_ Set.subset_union_right
    simp [D, S]
  obtain ⟨T, C₀, hr⟩ := rad_compare s.f y s.f_ne_zero (fun _ ↦ one_ne_zero) D
    (indicator_one_nonneg S) hcover
  -- The auxiliary residues may not lie in E, but their compositum with E can be fixed.
  obtain ⟨K, hK, hres⟩ := HeightMachine.res_mem _ s.f_generate T
  let := hK
  let E' := E ⊔ K
  let : NumberField E' := {}
  have hEE' : E ≤ E' := le_sup_left
  obtain ⟨C₁, hcharge⟩ := rad_le_extension E E' hEE'
  obtain ⟨C₂, hlower⟩ := divHt_lower ![L, D] ![a, -1] (by
    simpa [Fin.sum_univ_two, L, s.deg_lineDiv, hD, sub_eq_add_neg] using sub_pos.mpr hdeg)
  obtain ⟨C₃, hline⟩ := divHt_lineDiv s.f s.f_ne_zero
  let B := C₀ + C₁ - C₂ + a * C₃
  have hgood : ∀ᶠ P : Place qbar s.Fn in cofinite,
      (∀ i, (P.res ∘ s.f) i ∈ E) → (∀ i, (P.res ∘ s.f) i ≠ 0) →
        rad E (P.res ∘ s.f) ≤ a * projectiveHeight (P.res ∘ s.f) + B := by
    filter_upwards [hr, hres] with P hr hres hE hne
    have hT := hres E' (show K ≤ E' from le_sup_right) (by
      rintro _ ⟨i, rfl⟩
      exact hEE' (hE i))
    have hy : rad E' (P.res ∘ y) = 0 := by
      have h1 : ∀ i, (P.res ∘ y) i ∈ E' := by simp [y]
      simp [rad_eq h1, radical, y]
    have hbound : rad E' (P.res ∘ s.f) ≤ rad E' (P.res ∘ y) + divHt P D + C₀ :=
      hr E' hT
    rw [hy, zero_add] at hbound
    have hlower' : C₂ ≤ a * divHt P L - divHt P D := by
      simpa [Fin.sum_univ_two, sub_eq_add_neg] using hlower P
    have hline' := mul_le_mul_of_nonneg_left (abs_le.mp (hline P)).2 ha.le
    change a * (divHt P L - projectiveHeight (P.res ∘ s.f)) ≤ a * C₃ at hline'
    dsimp only [B]
    linarith only [hbound, hcharge (P.res ∘ s.f) hE hne, hlower', hline']
  -- Absorb the excess at the finitely many places not covered by the comparison.
  let excess := fun P : Place qbar s.Fn ↦
    rad E (P.res ∘ s.f) - a * projectiveHeight (P.res ∘ s.f)
  obtain ⟨A, hA⟩ := ((eventually_cofinite.mp hgood).image excess).bddAbove
  refine ⟨max B A, fun x hx hE ↦ ?_⟩
  obtain ⟨P, hP⟩ := s.exists_lift hx
  rw [← hP] at hE ⊢
  have hne : ∀ i, (P.res ∘ s.f) i ≠ 0 := by rw [hP]; exact hx.1
  by_cases hg : rad E (P.res ∘ s.f) ≤ a * projectiveHeight (P.res ∘ s.f) + B
  · exact hg.trans (add_le_add le_rfl (le_max_left B A))
  · have hm : excess P ≤ A := hA ⟨P, fun h ↦ hg (h hE hne), rfl⟩
    exact (sub_le_iff_le_add'.mp hm).trans (add_le_add le_rfl (le_max_right B A))

end AbcDConjecture.Images
