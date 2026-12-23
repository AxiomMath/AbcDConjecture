/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
import all AbcDConjecture.Arithmetic.Relation
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.ABC.Curve.HomogeneousEvaluation
import AbcDConjecture.Arithmetic.PrimitiveScaling
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.Radical.Basic

/-! # Vanishing on zero sums supported in two blocks -/

namespace AbcDConjecture.Arithmetic

open UniqueFactorizationMonoid

/-- Dilating just one block forces vanishing even at nonprimitive points. -/
public theorem eval_eq_zero_of_two_blocks
    {n d : ℕ} {a C : ℝ} (ha : 0 ≤ a) (P : MvPolynomial (Fin n) ℚ) (hp : P.IsHomogeneous d)
    (hbound : ∀ z : Fin (n + 1) → ℤ, IsPrimitiveRelation Finset.univ z →
      MvPolynomial.eval (fun i ↦ (z i.succ : ℚ)) P ≠ 0 →
      (Finset.univ.sup fun i ↦ (z i).natAbs : ℕ) ≤
        C * ((radical (∏ i, (z i).natAbs) : ℕ) : ℝ) ^ a)
    (I : Finset (Fin (n + 1))) (hI : I.Nonempty) (hJ : Iᶜ.Nonempty)
    (x : Fin (n + 1) → ℤ) (hx : ∀ i, x i ≠ 0) (hi : (∑ i ∈ I, x i) = 0)
    (hj : (∑ i ∈ Iᶜ, x i) = 0) : MvPolynomial.eval (fun i ↦ (x i.succ : ℚ)) P = 0 := by
  classical
  obtain ⟨i, hmem⟩ := hI
  obtain ⟨j, hjmem⟩ := hJ
  have hjnot : j ∉ I := Finset.mem_compl.mp hjmem
  let y (k : ℕ) (l : Fin (n + 1)) : ℤ := if l ∈ I then 2 ^ k * x l else x l
  have hynz (k : ℕ) (l : Fin (n + 1)) : y k l ≠ 0 := by
    by_cases hl : l ∈ I
    · simp [y, hl, hx l]
    · simpa [y, hl] using hx l
  have hysum (k : ℕ) : ∑ l, y k l = 0 := by
    rw [← I.sum_add_sum_compl (y k)]
    have hleft : ∑ l ∈ I, y k l = (2 : ℤ) ^ k * ∑ l ∈ I, x l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l hl ↦ ite_eq_left hl
    have hright : ∑ l ∈ Iᶜ, y k l = ∑ l ∈ Iᶜ, x l :=
      Finset.sum_congr rfl fun l hl ↦ ite_eq_right (Finset.mem_compl.mp hl)
    rw [hleft, hright, hi, hj, mul_zero, add_zero]
  let B : ℕ := ∏ l, 2 * (x l).natAbs
  have hB : 0 < B := by
    apply Nat.pos_of_ne_zero
    exact Finset.prod_ne_zero_iff.mpr fun l _ ↦ mul_ne_zero (by decide) (by simpa using hx l)
  let D : ℝ := max C 1 * (B : ℝ) ^ a
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (D * (x j).natAbs) (one_lt_two : (1 : ℝ) < 2)
  have hvanish (k : ℕ) (hk : K ≤ k) : MvPolynomial.eval (fun l ↦ (y k l.succ : ℚ)) P = 0 := by
    obtain ⟨g, z, hgpos, hg, hgcd⟩ := exists_primitive_scaling (y k) (by
      intro h
      exact hynz k i (congrFun h i))
    have hznz (l) : z l ≠ 0 := by
      intro hz
      exact hynz k l (by rw [hg, hz, mul_zero])
    have hprim : IsPrimitiveRelation Finset.univ z := by
      unfold IsPrimitiveRelation
      refine ⟨fun l _ ↦ hznz l, ?_, hgcd⟩
      have hgz : g * ∑ l, z l = 0 := by
        rw [Finset.mul_sum, Finset.sum_congr rfl (fun l _ ↦ (hg l).symm), hysum]
      exact (mul_eq_zero.mp hgz).resolve_left hgpos.ne'
    have habs (l) : (y k l).natAbs = g.natAbs * (z l).natAbs := by
      rw [hg, Int.natAbs_mul]
    -- Normalization cannot increase the radical; scaling introduces only the prime 2.
    have hdiv : (∏ l, (z l).natAbs) ∣ ∏ l, (y k l).natAbs :=
      Finset.prod_dvd_prod_of_dvd _ _ fun l _ ↦ ⟨g.natAbs, by rw [habs, Nat.mul_comm]⟩
    have hyprod : (∏ l, (y k l).natAbs) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ by simpa using hynz k l
    have habs_two : (2 : ℤ).natAbs = 2 := by decide
    have hrady (l) : radical (y k l).natAbs ∣ 2 * (x l).natAbs := by
      by_cases hl : l ∈ I
      · simp only [y, ite_eq_left hl, Int.natAbs_mul, Int.natAbs_pow, habs_two]
        exact radical_mul_dvd.trans
          (mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self) radical_dvd_self)
      · simp only [y, ite_eq_right hl]
        exact radical_dvd_self.trans (dvd_mul_left _ _)
    have hrad : radical (∏ l, (z l).natAbs) ≤ B :=
      Nat.le_of_dvd hB ((radical_dvd_radical hdiv hyprod).trans
        (radical_prod_dvd.trans (Finset.prod_dvd_prod_of_dvd _ _ fun l _ ↦ hrady l)))
    -- The unscaled coordinate bounds the common factor, while the scaled one grows.
    have hgj : g.natAbs ≤ (x j).natAbs := by
      have h : (x j).natAbs = g.natAbs * (z j).natAbs := by
        simpa only [y, ite_eq_right hjnot] using habs j
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero (by simpa using hx j)) ⟨_, h⟩
    have hwidth : (2 : ℕ) ^ k ≤ (x j).natAbs * Finset.univ.sup (fun l ↦ (z l).natAbs) := by
      have h : (2 : ℕ) ^ k * (x i).natAbs = g.natAbs * (z i).natAbs := by
        simpa only [y, ite_eq_left hmem, Int.natAbs_mul, Int.natAbs_pow, habs_two] using habs i
      calc
        (2 : ℕ) ^ k ≤ 2 ^ k * (x i).natAbs :=
          Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by simpa using hx i))
        _ = g.natAbs * (z i).natAbs := h
        _ ≤ _ := Nat.mul_le_mul hgj (Finset.le_sup (f := fun l ↦ (z l).natAbs) (Finset.mem_univ i))
    have hlarge : D < (Finset.univ.sup (fun l ↦ (z l).natAbs) : ℕ) := by
      have h := hK.trans_le ((pow_right_strictMono₀ (one_lt_two : (1 : ℝ) < 2)).monotone hk)
      have hw : (2 : ℝ) ^ k ≤ (x j).natAbs * (Finset.univ.sup (fun l ↦ (z l).natAbs) : ℕ) := by
        exact_mod_cast hwidth
      apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (x j).natAbs)
      rw [mul_comm ((x j).natAbs : ℝ) D]
      exact h.trans_le hw
    have hz : MvPolynomial.eval (fun l ↦ (z l.succ : ℚ)) P = 0 := by
      by_contra hne
      apply hlarge.not_ge
      refine (hbound z hprim hne).trans ?_
      calc
        _ ≤ max C 1 * ((radical (∏ l, (z l).natAbs) : ℕ) : ℝ) ^ a :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ ≤ D := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad) ha)
          (zero_le_one.trans (le_max_right _ _))
    have hscale : (fun l : Fin n ↦ (y k l.succ : ℚ)) =
        (g : ℚ) • (fun l : Fin n ↦ (z l.succ : ℚ)) := by
      funext l
      simp [hg l.succ]
    rw [hscale, ABC.Curve.eval_smul hp, hz, mul_zero]
  -- Restrict to the dilation line and use the infinitely many powers of two on it.
  let coord (l : Fin n) : Polynomial ℚ :=
    if l.succ ∈ I then Polynomial.X * Polynomial.C (x l.succ : ℚ)
    else Polynomial.C (x l.succ : ℚ)
  let Q := P.eval₂ Polynomial.C coord
  have hQ (t : ℚ) : Q.eval t = MvPolynomial.eval
      (fun l ↦ if l.succ ∈ I then t * (x l.succ : ℚ) else (x l.succ : ℚ)) P := by
    change Polynomial.evalRingHom t (P.eval₂ Polynomial.C coord) = _
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℚ := by
      ext1 r
      exact Polynomial.eval_C
    rw [MvPolynomial.hom_eval₂, hC]
    change MvPolynomial.eval _ P = _
    apply congrArg (fun v : Fin n → ℚ ↦ MvPolynomial.eval v P)
    funext l
    by_cases hl : l.succ ∈ I <;> simp [coord, hl, Polynomial.coe_evalRingHom]
  have hroot (k : ℕ) : Q.IsRoot ((2 : ℚ) ^ (K + k)) := by
    rw [Polynomial.IsRoot, hQ]
    have hv : (fun l : Fin n ↦ if l.succ ∈ I then (2 : ℚ) ^ (K + k) * (x l.succ : ℚ)
        else (x l.succ : ℚ)) = fun l ↦ (y (K + k) l.succ : ℚ) := by
      funext l
      by_cases hl : l.succ ∈ I <;> simp [y, hl]
    rw [hv]
    exact hvanish (K + k) (Nat.le_add_right K k)
  have hzero : Q = 0 := by
    by_contra hne
    let f (k : ℕ) : ℚ := 2 ^ (K + k)
    have hf : Function.Injective f := fun _ _ h ↦
      Nat.add_left_cancel ((pow_right_strictMono₀ (one_lt_two : (1 : ℚ) < 2)).injective h)
    exact (Set.infinite_range_of_injective hf)
      ((Polynomial.finite_setOfPred_isRoot hne).subset (Set.range_subset_iff.mpr hroot))
  simpa using (hQ 1).symm.trans (by rw [hzero, Polynomial.eval_zero])

end AbcDConjecture.Arithmetic
