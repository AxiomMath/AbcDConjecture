/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.Newton
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Choose.Basic
import AbcDConjecture.Sparse.WidthExamples.PurePowers
import AbcDConjecture.Sparse.WidthRational.Lift
import AbcDConjecture.Sparse.WidthRational.LiftGeometry
import AbcDConjecture.Sparse.WidthRational.LiftTerms
import AbcDConjecture.Sparse.WidthRational.LiftWidth
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Remark 2: the full affine degree simplex -/

namespace AbcDConjecture.Sparse

open scoped BigOperators

/-- Remark 2. A constant and all the top pure powers fill the affine degree simplex. -/
public theorem affine_pure_powers_width {n D : ℕ}
    {R : Type*} [CommSemiring R] (hn : 0 < n) (hD : 0 < D) (f : MvPolynomial (Fin n) R)
    (hdeg : f.totalDegree = D) (h0 : 0 ∈ f.support)
    (hpow : ∀ i, Finsupp.single i D ∈ f.support) :
    newtonPolytope f = convexHull ℝ (insert 0 (Set.range fun i : Fin n ↦
      exponentPoint ℝ (Finsupp.single i D))) ∧ newtonDim f = n ∧ cornerCount f = n + 1 ∧
      polyWidth f = D ∧ (cornerCount f * (f.support.card - 1).choose 2 < polyWidth f ↔
        (n + 1) * (f.support.card - 1).choose 2 < D) := by
  let p (i : Fin n) := exponentPoint ℝ (Finsupp.single i D)
  have hDreal : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hpoly : newtonPolytope f = convexHull ℝ (insert 0 (Set.range p)) := by
    apply le_antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨e, he, rfl⟩
      have hsum : ∑ i, e i ≤ D := by
        rw [← hdeg, ← Finsupp.sum_fintype e (fun _ a ↦ a) (fun _ ↦ rfl)]
        exact MvPolynomial.le_totalDegree he
      -- The weight left over after assigning `e i / D` to each pure power goes to zero.
      let a (i : Fin n) : ℝ := (e i : ℝ) / D
      have ha : ∑ i, a i ≤ 1 := by
        change (∑ i, (e i : ℝ) / D) ≤ 1
        rw [← Finset.sum_div, ← Nat.cast_sum, div_le_one₀ hDreal]
        exact Nat.cast_le.mpr hsum
      apply mem_convexHull_of_exists_fintype (Fin.cons (1 - ∑ i, a i) a) (Fin.cons 0 p)
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa only [Fin.cons_zero] using sub_nonneg.mpr ha
        · exact div_nonneg (Nat.cast_nonneg _) hDreal.le
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, sub_add_cancel]
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_range_self j)
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, smul_zero, zero_add]
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simpa [a, p, exponentPoint, Pi.smul_apply, smul_eq_mul] using
            div_mul_cancel₀ (e j : ℝ) hDreal.ne'
        · intro i _ hij
          simp [p, exponentPoint, Pi.smul_apply, Finsupp.single_eq_of_ne hij.symm]
        · simp
    · apply convexHull_mono
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, rfl⟩
      · exact ⟨0, h0, by funext i; simp [exponentPoint]⟩
      · exact ⟨Finsupp.single i D, hpow i, rfl⟩
  -- Ordinary homogenization turns the constant term into the new pure power.
  have hOne : 0 < (1 : ℕ) := Nat.one_pos
  obtain ⟨_, hliftSupport, _, hliftHom⟩ := powerHomogenize_terms f hOne
  have hliftPow (i : Fin (n + 1)) : Finsupp.single i D ∈ (powerHomogenize 1 f).support := by
    classical
    rw [hliftSupport]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · refine Finset.mem_image.mpr ⟨0, h0, ?_⟩
      ext k
      refine Fin.cases ?_ (fun l ↦ ?_) k <;> simp [liftExponent, hdeg]
    · refine Finset.mem_image.mpr ⟨Finsupp.single j D, hpow j, ?_⟩
      ext k
      refine Fin.cases ?_ (fun l ↦ ?_) k
      · simp [liftExponent, hdeg, ← Finsupp.degree_eq_sum]
      · simp [liftExponent, Finsupp.single_apply, Fin.succ_inj]
  have hHom : (powerHomogenize 1 f).IsHomogeneous D := by
    simpa only [one_mul, hdeg] using hliftHom
  obtain ⟨_, hdim, hcorners, hwidth, _⟩ :=
    pure_powers_width (by omega) hD (powerHomogenize 1 f) hHom hliftPow
  obtain ⟨hdimEq, hcornersEq⟩ := powerHomogenize_geometry f hOne
  have hdim' : newtonDim f = n := hdimEq.symm.trans (by simpa using hdim)
  have hcorners' : cornerCount f = n + 1 := hcornersEq.symm.trans hcorners
  have hwidth' : polyWidth f = D := by
    simpa only [formWidth_powerHomogenize f hOne, one_mul] using hwidth
  exact ⟨hpoly, hdim', hcorners', hwidth', by rw [hcorners', hwidth']⟩

end AbcDConjecture.Sparse
