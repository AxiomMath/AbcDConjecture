/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.Partial
public import AbcDConjecture.Sparse.WidthRational.LiftTerms
public import Mathlib.Algebra.MvPolynomial.Eval
import AbcDConjecture.Sparse.WidthRational.Lift
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finsupp.Defs

/-! # Termwise evaluation in the rational chart -/

namespace AbcDConjecture.Sparse

/-- All partial sums acquire the same nonzero denominator-clearing factor on the chart. -/
public theorem eval₂_powerHomogenize_partial {n d : ℕ}
    {R K : Type*} [CommSemiring R] [Field K] (φ : R →+* K) (f : MvPolynomial (Fin n) R)
    (hd : 0 < d) (x : Fin (n + 1) → K) (hx : x 0 ≠ 0) (I : Finset (Fin n →₀ ℕ))
    (hI : I ⊆ f.support) :
    MvPolynomial.eval₂ φ x (partialForm (powerHomogenize d f)
      (I.image (liftExponent f.totalDegree d))) =
    x 0 ^ (d * f.totalDegree) * MvPolynomial.eval₂ φ (fun i ↦ (x i.succ / x 0) ^ d)
      (partialForm f I) := by
  obtain ⟨hinj, _, hcoeff, _⟩ := powerHomogenize_terms f hd
  simp only [partialForm, MvPolynomial.eval₂_sum, Finset.mul_sum]
  rw [Finset.sum_image (hinj f.totalDegree).injOn]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hs : (∑ i, e i) ≤ f.totalDegree := by
    simpa only [Finsupp.sum_fintype e (fun _ k ↦ k) (fun _ ↦ rfl)] using
      MvPolynomial.le_totalDegree (hI he)
  simp only [MvPolynomial.eval₂_monomial, hcoeff, Finsupp.prod_pow]
  rw [mul_left_comm (x 0 ^ _) (φ (f.coeff e))]
  congr 1
  rw [Fin.prod_univ_succ]
  simp only [liftExponent, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.cons_zero,
    Fin.cons_succ, ← pow_mul, div_pow]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← mul_div_assoc]
  apply (eq_div_iff_mul_eq (pow_ne_zero _ hx)).2
  rw [mul_right_comm, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hs]

end AbcDConjecture.Sparse
