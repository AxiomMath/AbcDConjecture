/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Identities.Definitions
public import AbcDConjecture.Geometry.Plane.Descent.Pullback
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Card
import AbcDConjecture.Geometry.Plane.Descent.BinaryForms
import AbcDConjecture.Identities.RootCount
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Ideal.Operations

/-! # Substitution on the entire parameter line for Remark 5.1 -/

public section

namespace AbcDConjecture.Identities

open Polynomial AbcDConjecture.Plane.Descent

/-- In the function field, the polynomial substitution is evaluation with the denominator
cleared to the prescribed degree. -/
theorem binaryEval_num_denom {K : Type*} [Field K] {n : ℕ} {p : Polynomial K}
    (hp : p.natDegree ≤ n) (w : RatFunc K) :
    algebraMap (Polynomial K) (RatFunc K) (binaryEval n p w.num w.denom) =
      (algebraMap (Polynomial K) (RatFunc K) w.denom) ^ n * aeval w p := by
  let F := IsScalarTower.toAlgHom K (Polynomial K) (RatFunc K)
  change F (binaryEval n p w.num w.denom) = _
  rw [map_binaryEval]
  change binaryEval n p (algebraMap (Polynomial K) (RatFunc K) w.num)
    (algebraMap (Polynomial K) (RatFunc K) w.denom) = _
  rw [binaryEval_finite hp _ (RatFunc.algebraMap_ne_zero w.denom_ne_zero), RatFunc.num_div_denom]

open Classical in
/-- Degree and values of a cleared substitution, extending the evaluation formula in Remark 5.1
to the entire parameter line, including the parameters mapping to infinity. -/
theorem IsPullback.values {K ι : Type*} [Field K] [Fintype ι] [Nonempty ι]
    {f G : ι → Polynomial K} {w : RatFunc K} (h : IsPullback f G w) (hG : IsIdentity G)
    (hw : 0 < binaryDegree K w) :
    let e := binaryDegree K w
    maxCoordinateDegree f = e * maxCoordinateDegree G ∧
      (∀ r : Option K,
        let a := r.elim (w.num.coeff e) w.num.eval
        let b := r.elim (w.denom.coeff e) w.denom.eval
        ∃ c : K, c ≠ 0 ∧ ∀ i, parameterValue f r i =
          c * parameterValue G (if b = 0 then none else some (a / b)) i) ∧
      (w.denom.rootSet K).ncard ≤ e := by
  classical
  obtain ⟨c, hc, hf⟩ := h
  let e := binaryDegree K w
  let d := maxCoordinateDegree G
  let a (r : Option K) := r.elim (w.num.coeff e) w.num.eval
  let b (r : Option K) := r.elim (w.denom.coeff e) w.denom.eval
  have ha : w.num.natDegree ≤ e := le_max_left ..
  have hb : w.denom.natDegree ≤ e := le_max_right ..
  have hpair (r : Option K) : a r ≠ 0 ∨ b r ≠ 0 := by
    cases r with
    | none =>
      rcases le_total w.num.natDegree w.denom.natDegree with hle | hle
      · right
        change w.denom.coeff e ≠ 0
        rw [show e = w.denom.natDegree from max_eq_right hle, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr w.denom_ne_zero
      · left
        change w.num.coeff e ≠ 0
        have he : e = w.num.natDegree := max_eq_left hle
        have hp : 0 < w.num.natDegree := he ▸ hw
        rw [he, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr (fun hzero ↦ by simp [hzero] at hp)
    | some x =>
      change w.num.eval x ≠ 0 ∨ w.denom.eval x ≠ 0
      by_contra! hz
      obtain ⟨u, v, huv⟩ := w.isCoprime_num_denom
      have heval := congrArg (fun p : Polynomial K ↦ p.eval x) huv
      simp [eval_add, eval_mul, hz.1, hz.2] at heval
  have hroot (x : K) : ∃ i, (G i).eval x ≠ 0 := by
    obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp
      (show (1 : Polynomial K) ∈ Ideal.span (Set.range G) by simp [hG.span_eq_top])
    by_contra! hz
    have heval := congrArg (fun p : Polynomial K ↦ p.eval x) hu
    simp [eval_finsetSum, eval_mul, hz] at heval
  have heval (r : Option K) (i : ι) :
      r.elim ((f i).coeff (e * d)) (f i).eval = c * binaryEval d (G i) (a r) (b r) := by
    cases r with
    | none =>
      change (f i).coeff (e * d) = c * binaryEval d (G i) (w.num.coeff e) (w.denom.coeff e)
      rw [hf i, coeff_C_mul, Nat.mul_comm e d, coeff_binaryEval (G i) _ _ ha hb]
    | some x =>
      have hm := map_binaryEval (aeval x : Polynomial K →ₐ[K] K) d (G i) w.num w.denom
      simp only [aeval_def, Algebra.algebraMap_self, eval₂_id] at hm
      change (f i).eval x = c * binaryEval d (G i) (w.num.eval x) (w.denom.eval x)
      rw [hf i, eval_mul, eval_C, hm]
  have hdeg : maxCoordinateDegree f = e * d := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · rw [hf i, Nat.mul_comm e d]
      exact (natDegree_C_mul_le _ _).trans (natDegree_binaryEval_le (G i) _ _ ha hb)
    · obtain ⟨i, hi⟩ := exists_binaryEval_ne_zero G hG.ne_zero hroot (hpair none)
      have hi' : (f i).coeff (e * d) ≠ 0 := by
        rw [show (f i).coeff (e * d) = c * binaryEval d (G i) (a none) (b none) from heval none i]
        exact mul_ne_zero hc hi
      exact (le_natDegree_of_ne_zero hi').trans (degree_le_max f i)
  have hvalue (r : Option K) (i : ι) :
      parameterValue f r i = c * binaryEval d (G i) (a r) (b r) := by
    simpa only [parameterValue, hdeg] using heval r i
  refine ⟨hdeg, ?_, (ncard_rootSet_le w.denom K).trans hb⟩
  intro r
  change ∃ s : K, s ≠ 0 ∧ ∀ i, parameterValue f r i =
    s * parameterValue G (if b r = 0 then none else some (a r / b r)) i
  by_cases hbr : b r = 0
  · have har : a r ≠ 0 := (hpair r).resolve_right (not_not_intro hbr)
    refine ⟨c * a r ^ d, mul_ne_zero hc (pow_ne_zero _ har), fun i ↦ ?_⟩
    rw [ite_eq_left hbr, hvalue, hbr, binaryEval_infty]
    simp only [parameterValue, Option.elim_none, Algebra.algebraMap_self, RingHom.id_apply, d]
    ac_rfl
  · refine ⟨c * b r ^ d, mul_ne_zero hc (pow_ne_zero _ hbr), fun i ↦ ?_⟩
    rw [ite_eq_right hbr, hvalue, binaryEval_finite (n := d) (degree_le_max G i) _ hbr]
    simp only [parameterValue, Option.elim_some, aeval_def, Algebra.algebraMap_self, eval₂_id,
      mul_assoc]

end AbcDConjecture.Identities
