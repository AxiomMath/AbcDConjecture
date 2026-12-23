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
public import AbcDConjecture.Sparse.WidthRational.Points
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Finite.Basic
import AbcDConjecture.Sparse.Partial
import AbcDConjecture.Sparse.WidthExamples.Simplex
import AbcDConjecture.Sparse.WidthGeometry.PolyPositive
import AbcDConjecture.Sparse.ShortSubsum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Set.Operations
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Ineq

/-! # Remark 1: infinitely many rational zeros at width one -/

namespace AbcDConjecture.Sparse

open MvPolynomial

/-- Remark 1. Every parameter gives a zero; precisely two explicit conditions on the
parameter exclude vanishing subsums. -/
public theorem affine_width_one_example {D : ℕ} (hD : 0 < D) :
    let f : MvPolynomial (Fin 2) ℤ := X 0 + 1 - X 1 ^ D
    f.support = {Finsupp.single 0 1, 0, Finsupp.single 1 D} ∧ f.support.card = 3 ∧
      newtonDim f = 2 ∧ cornerCount f = 3 ∧ polyWidth f = 1 ∧
      (∀ z : ℚ, eval₂ (Int.castRingHom ℚ) ![z ^ D - 1, z] f = 0 ∧
        (![z ^ D - 1, z] ∈ rationalPowerPoints f 1 ↔ z ≠ 0 ∧ z ^ D ≠ 1)) ∧
      (rationalPowerPoints f 1).Infinite := by
  classical
  intro f
  let a : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let b : Fin 2 →₀ ℕ := Finsupp.single 1 D
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have ha : a ≠ 0 := by simp [a]
  have hb : b ≠ 0 := by simp [b, hD.ne']
  have hab : a ≠ b := by
    intro h
    simpa [a, b, h01] using DFunLike.congr_fun h (0 : Fin 2)
  have hcoeff (e : Fin 2 →₀ ℕ) :
      f.coeff e = (if a = e then 1 else 0) + (if 0 = e then 1 else 0) -
        (if b = e then 1 else 0) := by
    simp only [f, a, b, coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_X, coeff_one, coeff_X_pow]
  have hca : f.coeff a = 1 := by simp [hcoeff, ha.symm, hab.symm]
  have hc0 : f.coeff 0 = 1 := by simp [hcoeff, ha, hb]
  have hcb : f.coeff b = -1 := by simp [hcoeff, hab, hb.symm]
  have hs : f.support = {a, 0, b} := by
    ext e
    rw [mem_support_iff]
    by_cases hae : a = e
    · subst e
      simp [hca]
    by_cases h0e : 0 = e
    · subst e
      simp [hc0]
    by_cases hbe : b = e
    · subst e
      simp [hcb]
    simp [hcoeff, hae, h0e, hbe, Ne.symm hae, Ne.symm h0e, Ne.symm hbe]
  have hcard : f.support.card = 3 := by
    rw [hs, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hb.symm]
    · simp [ha, hab]
  -- The two coordinate projections of a zero affine relation give the axis coefficients.
  let p : Fin 3 → Fin 2 → ℝ := ![exponentPoint ℝ a, exponentPoint ℝ 0, exponentPoint ℝ b]
  have hpoly : newtonPolytope f = convexHull ℝ (Set.range p) := by
    rw [newtonPolytope, hs]
    congr 1
    ext x
    simp [p, or_comm, or_left_comm]
  have hind : AffineIndependent ℝ p := by
    apply (affineIndependent_iff_of_fintype ℝ p).2
    intro w hsum hzero i
    rw [Finset.weightedVSub_eq_linear_combination _ hsum, Fin.sum_univ_three] at hzero
    have hw0 : w 0 = 0 := by
      simpa [p, a, b, exponentPoint, h01, Pi.smul_apply] using congrFun hzero (0 : Fin 2)
    have hw2 : w 2 = 0 := by
      have hprod : w 2 * (D : ℝ) = 0 := by
        simpa [p, a, b, exponentPoint, h01.symm, Pi.smul_apply, smul_eq_mul] using
          congrFun hzero (1 : Fin 2)
      exact (mul_eq_zero.mp hprod).resolve_right (Nat.cast_pos.mpr hD).ne'
    have hw1 : w 1 = 0 := by simpa [Fin.sum_univ_three, hw0, hw2] using hsum
    fin_cases i <;> assumption
  have hinvariants : newtonDim f = 2 ∧ cornerCount f = 3 := by
    simpa using newton_simplex_invariants f p hind hpoly
  have hwidth : polyWidth f = 1 := by
    apply le_antisymm _ (polyWidth_pos f (by decide) hinvariants.1)
    let w : Fin 2 → ℤ := Pi.single 0 1
    have hw : w ≠ 0 := by
      intro h
      simpa [w] using congrFun h (0 : Fin 2)
    have hspread : weightSpread f.support (Finsupp.weight w) = 1 := by
      rw [weightSpread, hs]
      norm_num [Finset.sup_insert, Finset.sup_singleton, Finsupp.weight_single, w, a, b,
        Pi.single_apply, h01.symm]
    exact Nat.sInf_le ⟨w, hw, hspread⟩
  let r (z : ℚ) : Fin 2 → ℚ := ![z ^ D - 1, z]
  have hfamily (z : ℚ) : eval₂ (Int.castRingHom ℚ) (r z) f = 0 ∧
      (r z ∈ rationalPowerPoints f 1 ↔ z ≠ 0 ∧ z ^ D ≠ 1) := by
    let ev := eval₂ (Int.castRingHom ℚ) (r z)
    have hz : ev f = 0 := by simp [ev, f, r, eval₂_sub]
    refine ⟨hz, ?_⟩
    simp only [rationalPowerPoints, Set.mem_ofPred_eq, pow_one]
    change (ev f = 0 ∧ ∀ I, I.Nonempty → I ⊂ f.support → ev (partialForm f I) ≠ 0) ↔ _
    let t (e : Fin 2 →₀ ℕ) : ℚ := ev (monomial e (f.coeff e))
    have ht (I : Finset (Fin 2 →₀ ℕ)) : ev (partialForm f I) = ∑ e ∈ I, t e := by
      simp [ev, partialForm, t]
    have htotal : ∑ e ∈ f.support, t e = 0 := by
      simpa only [ev, eval₂_sum, t] using (congrArg ev f.as_sum).symm.trans hz
    have hta : t a = z ^ D - 1 := by
      simp [t, ev, hca, a, eval₂_monomial, r]
    have ht0 : t 0 = 1 := by simp [t, ev, hc0, eval₂_monomial]
    have htb : t b = -(z ^ D) := by
      simp [t, ev, hcb, b, eval₂_monomial, r]
    constructor
    · rintro ⟨_, hpartial⟩
      have hterm (e : Fin 2 →₀ ℕ) (he : e ∈ f.support) : t e ≠ 0 := by
        have hproper : {e} ⊂ f.support := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr he, ?_⟩
          intro h
          rw [← h, Finset.card_singleton] at hcard
          contradiction
        simpa [ht] using hpartial {e} (Finset.singleton_nonempty e) hproper
      have ha' := hterm a (by simp [hs])
      have hb' := hterm b (by simp [hs])
      rw [hta, sub_ne_zero] at ha'
      rw [htb, neg_ne_zero] at hb'
      exact ⟨fun h ↦ hb' (by rw [h, zero_pow hD.ne']), ha'⟩
    · rintro ⟨hz0, hz1⟩
      refine ⟨hz, fun I hI hproper ↦ ?_⟩
      rw [ht]
      refine subsum_ne_zero_of_card_le_three hcard.le htotal ?_ hI hproper
      intro e he
      simp only [hs, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rwa [hta, sub_ne_zero]
      · rw [ht0]
        exact one_ne_zero
      · rw [htb, neg_ne_zero]
        exact pow_ne_zero D hz0
  refine ⟨hs, hcard, hinvariants.1, hinvariants.2, hwidth, hfamily, ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ r ((n : ℚ) + 2)) ?_ ?_
  · intro m n h
    have he : (m : ℚ) + 2 = (n : ℚ) + 2 := congrFun h (1 : Fin 2)
    exact Nat.cast_inj.mp (add_right_cancel he)
  · intro n
    have hn : 1 < (n : ℚ) + 2 :=
      (show (1 : ℚ) < 2 by norm_num).trans_le (le_add_of_nonneg_left (Nat.cast_nonneg n))
    exact (hfamily _).2.mpr ⟨(zero_lt_one.trans hn).ne', (one_lt_pow₀ hn hD.ne').ne'⟩

end AbcDConjecture.Sparse
