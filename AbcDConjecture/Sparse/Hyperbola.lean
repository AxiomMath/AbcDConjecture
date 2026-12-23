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
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
import AbcDConjecture.Sparse.Partial
import AbcDConjecture.Sparse.WidthExamples.Simplex
import AbcDConjecture.Sparse.WidthGeometry.IntegralNormal
import AbcDConjecture.Sparse.ShortSubsum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic

/-! # Remark 1: the deficient-dimensional ninth-power hyperbola example -/

namespace AbcDConjecture.Sparse

open MvPolynomial

private theorem eval₂_rescale_of_constant_weight {n : ℕ} (f : MvPolynomial (Fin n) ℤ)
    {w : Fin n → ℤ} {c : ℤ} (hw : ∀ e ∈ f.support, Finsupp.weight w e = c)
    (r : Fin n → ℚ) {t : ℚ} (ht : t ≠ 0) :
    eval₂ (Int.castRingHom ℚ) (fun i ↦ t ^ w i * r i) f =
      t ^ c * eval₂ (Int.castRingHom ℚ) r f := by
  have hpow (s : Finset (Fin n)) (a : Fin n → ℤ) :
      (∏ i ∈ s, t ^ a i) = t ^ (∑ i ∈ s, a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ht]
  have hprod (e : Fin n →₀ ℕ) :
      (∏ i ∈ e.support, (t ^ w i) ^ e i) = t ^ Finsupp.weight w e := by
    rw [Finsupp.weight_apply, Finsupp.sum, ← hpow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← zpow_natCast, ← zpow_mul, Int.nsmul_eq_mul, mul_comm]
  simp only [eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  -- Only the rescaling parameter needs to be a unit; the coordinates use natural powers.
  simp only [mul_pow, Finset.prod_mul_distrib, hprod, hw e he]
  ac_rfl

private noncomputable def ninthExponent (k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 k + Finsupp.single 1 k

private theorem ninthExponent_apply (k : ℕ) (i : Fin 2) : ninthExponent k i = k := by
  fin_cases i <;> simp [ninthExponent]

private theorem ninthExponent_injective : Function.Injective ninthExponent := by
  intro j k h
  simpa only [ninthExponent_apply] using congrArg (fun e : Fin 2 →₀ ℕ ↦ e 0) h

private noncomputable def ninthPoly : MvPolynomial (Fin 2) ℤ :=
  X 0 ^ 9 * X 1 ^ 9 - 3 * X 0 * X 1 + 2

private theorem ninth_monomial (k : ℕ) (c : ℤ) :
    monomial (ninthExponent k) c = C c * X 0 ^ k * X 1 ^ k := by
  rw [ninthExponent, monomial_add_single, C_mul_X_pow_eq_monomial]

private theorem ninth_expansion :
    ninthPoly = monomial (ninthExponent 9) 1 - monomial (ninthExponent 1) 3 +
      monomial (ninthExponent 0) 2 := by
  simp [ninthPoly, ninth_monomial]

private theorem ninth_coefficients :
    ninthPoly.coeff (ninthExponent 9) = 1 ∧ ninthPoly.coeff (ninthExponent 1) = -3 ∧
      ninthPoly.coeff (ninthExponent 0) = 2 := by
  rw [ninth_expansion]
  norm_num [coeff_sub, ninthExponent_injective.eq_iff]

private theorem ninth_support :
    ninthPoly.support = {ninthExponent 0, ninthExponent 1, ninthExponent 9} := by
  ext e
  simp only [Finset.mem_insert, Finset.mem_singleton, mem_support_iff]
  rcases ninth_coefficients with ⟨h₉, h₁, h₀⟩
  constructor
  · contrapose!
    rintro ⟨h₀', h₁', h₉'⟩
    rw [ninth_expansion]
    simp [Ne.symm h₀', Ne.symm h₁', Ne.symm h₉']
  · rintro (rfl | rfl | rfl) <;> norm_num [h₀, h₁, h₉]

private theorem ninth_card : ninthPoly.support.card = 3 := by
  norm_num [ninth_support, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
    ninthExponent_injective.eq_iff]

private theorem ninth_segment :
    newtonPolytope ninthPoly = segment ℝ 0 (fun _ ↦ 9) := by
  let v : Fin 2 → ℝ := fun _ ↦ 9
  change _ = segment ℝ 0 v
  rw [← convexHull_pair]
  have hp₀ : exponentPoint ℝ (ninthExponent 0) = 0 := by
    ext i
    simp [exponentPoint, ninthExponent_apply]
  have hp₁ : exponentPoint ℝ (ninthExponent 1) = (1 / 9 : ℝ) • v := by
    ext i
    norm_num [exponentPoint, ninthExponent_apply, v, smul_eq_mul]
  have hp₉ : exponentPoint ℝ (ninthExponent 9) = v := by
    ext i
    norm_num [exponentPoint, ninthExponent_apply, v]
  rw [newtonPolytope, ninth_support]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    hp₀, hp₁, hp₉]
  have h₀ : (0 : Fin 2 → ℝ) ∈ convexHull ℝ {0, v} := subset_convexHull ℝ _ (by simp)
  have h₉ : v ∈ convexHull ℝ {0, v} := subset_convexHull ℝ _ (by simp)
  refine le_antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono ?_)
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact h₀
    · exact (convex_convexHull ℝ _).smul_mem_of_zero_mem h₀ h₉ (by norm_num)
    · exact h₉
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
    exact hp.imp_right Or.inr

private theorem ninth_invariants : newtonDim ninthPoly = 1 ∧ cornerCount ninthPoly = 2 := by
  let v : Fin 2 → ℝ := fun _ ↦ 9
  have hv : (0 : Fin 2 → ℝ) ≠ v := by
    intro h
    have hcoord := congrFun h (0 : Fin 2)
    norm_num [v] at hcoord
  have hp : newtonPolytope ninthPoly = convexHull ℝ (Set.range ![0, v]) := by
    rw [Matrix.range_cons_cons_empty, convexHull_pair, ninth_segment]
  simpa using newton_simplex_invariants ninthPoly ![0, v] (affineIndependent_of_ne ℝ hv) hp

private theorem ninth_width : polyWidth ninthPoly = 0 := by
  let w : Fin 2 → ℤ := ![1, -1]
  have hw : w ≠ 0 := by
    intro h
    have hcoord := congrFun h (0 : Fin 2)
    norm_num [w] at hcoord
  have hweight (k : ℕ) : Finsupp.weight w (ninthExponent k) = 0 := by
    rw [Finsupp.weight_eq_sum, Fin.sum_univ_two]
    simp [ninthExponent_apply, w]
  have hconst : ∀ e ∈ ninthPoly.support, Finsupp.weight w e = 0 := by
    rw [ninth_support]
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact hweight _
  refine Nat.sInf_eq_zero.mpr (Or.inl ⟨w, hw, ?_⟩)
  simp only [weightSpread, Finset.sup_eq_zero]
  intro e he e' he'
  simp [hconst e he, hconst e' he']

private theorem ninth_reciprocal_mem (t : ℚ) (ht : t ≠ 0) :
    ![t, 1 / t] ∈ rationalPowerPoints ninthPoly 1 := by
  let r : Fin 2 → ℚ := ![t, 1 / t]
  have hEval (k : ℕ) (a : ℤ) :
      eval₂ (Int.castRingHom ℚ) r (monomial (ninthExponent k) a) = (a : ℚ) := by
    rw [ninth_monomial, eval₂_mul, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X_pow]
    change (a : ℚ) * t ^ k * (1 / t) ^ k = _
    rw [mul_assoc, ← mul_pow, mul_one_div_cancel ht, one_pow, mul_one]
  have hroot : eval₂ (Int.castRingHom ℚ) r ninthPoly = 0 := by
    norm_num [ninth_expansion, eval₂_add, eval₂_sub, hEval]
  change r ∈ rationalPowerPoints ninthPoly 1
  simp only [rationalPowerPoints, Set.mem_ofPred_eq, pow_one]
  refine ⟨hroot, fun I hi hI ↦ ?_⟩
  rw [partialForm, eval₂_sum]
  refine subsum_ne_zero_of_card_le_three ninth_card.le ?_ ?_ hi hI
  · rwa [← eval₂_sum, support_sum_monomial_coeff]
  · intro e he
    have hc : (ninthPoly.coeff e : ℚ) ≠ 0 := by exact_mod_cast (mem_support_iff.mp he)
    rw [ninth_support] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact (hEval _ _).trans_ne hc

/-- Remark 1. Integral normals rescale all rational zeros; the ninth-power example has
infinitely many nondegenerate zeros in ambient dimension two. -/
public theorem affine_hyperbola_ninth :
    (∀ {n : ℕ} (f : MvPolynomial (Fin n) ℤ), newtonDim f < n →
      ∃ w : Fin n → ℤ, w ≠ 0 ∧ ∃ c : ℤ, (∀ e ∈ f.support, Finsupp.weight w e = c) ∧
        ∀ r : Fin n → ℚ, eval₂ (Int.castRingHom ℚ) r f = 0 → ∀ t : ℚ, t ≠ 0 →
          eval₂ (Int.castRingHom ℚ) (fun i ↦ t ^ w i * r i) f = 0) ∧
    (let x := X (R := ℤ) (0 : Fin 2)
     let y := X (R := ℤ) (1 : Fin 2)
     let f := x ^ 9 * y ^ 9 - 3 * x * y + 2
     f.support = {0, Finsupp.single 0 1 + Finsupp.single 1 1,
       Finsupp.single 0 9 + Finsupp.single 1 9} ∧ f.support.card = 3 ∧
       newtonDim f = 1 ∧ cornerCount f = 2 ∧ polyWidth f = 0 ∧
       (∀ t : ℚ, t ≠ 0 → ![t, 1 / t] ∈ rationalPowerPoints f 1) ∧
       (rationalPowerPoints f 1).Infinite) := by
  constructor
  · intro n f h
    obtain ⟨w, hw₀, c, hw⟩ := exists_integral_normal f h
    refine ⟨w, hw₀, c, hw, fun r hr t ht ↦ ?_⟩
    rw [eval₂_rescale_of_constant_weight f hw r ht, hr, mul_zero]
  obtain ⟨hdim, hcorners⟩ := ninth_invariants
  refine ⟨?_, ninth_card, hdim, hcorners, ninth_width, ninth_reciprocal_mem, ?_⟩
  · simpa [ninthPoly, ninthExponent] using ninth_support
  · let p (j : ℕ) : Fin 2 → ℚ := ![((j + 1 : ℕ) : ℚ), 1 / ((j + 1 : ℕ) : ℚ)]
    refine Set.infinite_of_injective_forall_mem (f := p) ?_ ?_
    · intro j k h
      have hcoord := congrFun h (0 : Fin 2)
      change ((j + 1 : ℕ) : ℚ) = ((k + 1 : ℕ) : ℚ) at hcoord
      exact Nat.succ.inj (by exact_mod_cast hcoord)
    · intro j
      exact ninth_reciprocal_mem _ (by exact_mod_cast Nat.succ_ne_zero j)

end AbcDConjecture.Sparse
