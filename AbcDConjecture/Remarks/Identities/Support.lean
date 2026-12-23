/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Identities.RootCount
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Group.Irreducible.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv

/-! # Degrees and support of the eighth-power coordinates -/

namespace AbcDConjecture

open Polynomial
open scoped BigOperators

private theorem eval_ne_zero_of_other_root {K : Type*} [Field K]
    (f : Fin 4 → Polynomial K) (hsf : Squarefree (∏ i, f i))
    {i j : Fin 4} (hij : i ≠ j) {a : K} (hi : (f i).eval a = 0) : (f j).eval a ≠ 0 := by
  intro hj
  have h₁ : X - C a ∣ f i := dvd_iff_isRoot.mpr hi
  have h₂ : X - C a ∣ ∏ k ∈ Finset.univ.erase i, f k :=
    (dvd_iff_isRoot.mpr hj).trans (Finset.dvd_prod_of_mem f
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩))
  have h := mul_dvd_mul h₁ h₂
  rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h
  exact (irreducible_X_sub_C a).not_isUnit (hsf _ h)

/-- For squarefree underlying product, the coordinates `rᵢ² xᵢ⁸` have common degree
`8δ + 2` and mark `4δ + 4` points. They have no basepoint, are pairwise nonproportional, and
satisfy `D ≥ (5/3)(N - 2)`, with equality exactly when `δ = 1`. -/
public theorem sq_mul_pow_eight_numerics {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (r x : Fin 4 → Polynomial K) {δ : ℕ} (hδ : 0 < δ)
    (hr : ∀ i, (r i).natDegree = 1) (hx : ∀ i, (x i).natDegree = δ)
    (hsf : Squarefree (∏ i, r i * x i)) :
    let y : Fin 4 → Polynomial K := fun i ↦ r i ^ 2 * x i ^ 8
    maxCoordinateDegree y = 8 * δ + 2 ∧ geometricRootCount y = 4 * δ + 4 ∧
    (∀ a, ∃ i, (y i).eval a ≠ 0) ∧
    (∀ ⦃i j⦄, i ≠ j → ∀ a, y i ≠ C a * y j) ∧
    (5 / 3 : ℝ) * ((geometricRootCount y : ℝ) - 2) ≤ (maxCoordinateDegree y : ℝ) ∧
    ((5 / 3 : ℝ) * ((geometricRootCount y : ℝ) - 2) = (maxCoordinateDegree y : ℝ) ↔ δ = 1) := by
  classical
  intro y
  let f : Fin 4 → Polynomial K := fun i ↦ r i * x i
  have hr₀ (i : Fin 4) : r i ≠ 0 := by
    intro h
    simpa [h] using hr i
  have hx₀ (i : Fin 4) : x i ≠ 0 := by
    intro h
    exact hδ.ne' (by simpa [h] using (hx i).symm)
  have hf₀ (i : Fin 4) : f i ≠ 0 := mul_ne_zero (hr₀ i) (hx₀ i)
  have hy₀ (i : Fin 4) : y i ≠ 0 := mul_ne_zero (pow_ne_zero _ (hr₀ i)) (pow_ne_zero _ (hx₀ i))
  have hydeg (i : Fin 4) : (y i).natDegree = 8 * δ + 2 := by
    simp only [y, natDegree_mul (pow_ne_zero _ (hr₀ i)) (pow_ne_zero _ (hx₀ i)),
      natDegree_pow, hr i, hx i]
    omega
  have hD : maxCoordinateDegree y = 8 * δ + 2 := by
    unfold maxCoordinateDegree
    apply le_antisymm
    · exact Finset.sup_le (fun i _ ↦ (hydeg i).le)
    · rw [← hydeg 0]
      exact Finset.le_sup (f := fun i ↦ (y i).natDegree) (Finset.mem_univ (0 : Fin 4))
  have heval (i : Fin 4) (a : K) : (y i).eval a = 0 ↔ (f i).eval a = 0 := by
    simp [y, f, mul_eq_zero]
  have hsupp : (∏ i, y i).roots.toFinset = (∏ i, f i).roots.toFinset := by
    ext a
    have hyprod : (∏ i, y i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hy₀ i
    have hfprod : (∏ i, f i) ≠ 0 := hsf.ne_zero
    simp only [Multiset.mem_toFinset, mem_roots hyprod, mem_roots hfprod, isRoot_prod]
    simp only [IsRoot, heval]
  have hN : geometricRootCount y = 4 * δ + 4 := by
    have hsep : (∏ i, f i).Separable := PerfectField.separable_iff_squarefree.mpr hsf
    unfold geometricRootCount
    rw [hsupp, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      IsAlgClosed.card_roots_eq_natDegree, natDegree_prod Finset.univ f (fun i _ ↦ hf₀ i)]
    simp only [hydeg, hD, lt_self_iff_false, exists_false, ite_false, add_zero]
    rw [Finset.sum_const_nat (m := 1 + δ) (fun i _ ↦ by
      simp [f, natDegree_mul (hr₀ i) (hx₀ i), hr i, hx i]), Finset.card_fin]
    omega
  have hdisjoint {i j : Fin 4} (hij : i ≠ j) {a : K} (hi : (y i).eval a = 0) :
      (y j).eval a ≠ 0 :=
    fun hj ↦ eval_ne_zero_of_other_root f hsf hij ((heval i a).mp hi) ((heval j a).mp hj)
  refine ⟨hD, hN, ?_, ?_, ?_, ?_⟩
  · intro a
    by_cases h : (y 0).eval a = 0
    · exact ⟨1, hdisjoint (by decide) h⟩
    · exact ⟨0, h⟩
  · intro i j hij c hprop
    have hnonconst : (y j).degree ≠ 0 := by
      intro h
      have hz : (y j).natDegree = 0 := natDegree_eq_of_degree_eq_some h
      rw [hydeg] at hz
      omega
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (y j) hnonconst
    have hz : (y i).eval a = 0 := by
      rw [hprop, eval_mul, show (y j).eval a = 0 from ha, mul_zero]
    exact hdisjoint hij hz ha
  · rw [hD, hN]
    have hδ' : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
    push_cast
    linarith
  · rw [hD, hN]
    push_cast
    constructor
    · intro h
      have hδ' : (δ : ℝ) = 1 := by linarith
      exact_mod_cast hδ'
    · rintro rfl
      norm_num

/-- A zero sum of the eighth-power coordinates is a nonconstant polynomial relation when the
underlying product is squarefree. -/
public theorem sq_mul_pow_eight_relation {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (r x : Fin 4 → Polynomial K) {δ : ℕ} (hδ : 0 < δ)
    (hr : ∀ i, (r i).natDegree = 1) (hx : ∀ i, (x i).natDegree = δ)
    (hsf : Squarefree (∏ i, r i * x i)) (hsum : ∑ i, r i ^ 2 * x i ^ 8 = 0) :
    IsNonconstantPolynomialRelation (fun i ↦ r i ^ 2 * x i ^ 8) := by
  let y : Fin 4 → Polynomial K := fun i ↦ r i ^ 2 * x i ^ 8
  change IsNonconstantPolynomialRelation y
  obtain ⟨-, -, hbase, hpair, -, -⟩ := sq_mul_pow_eight_numerics r x hδ hr hx hsf
  have hy₀ (i : Fin 4) : y i ≠ 0 := by
    intro h
    apply hpair (i := i) (j := i + 1) (by omega) 0
    change y i = C 0 * y (i + 1)
    simpa using h
  refine ⟨hy₀, hsum, hbase, ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨a, ha⟩ := hp 0
  obtain ⟨b, hb⟩ := hp 1
  have hb₀ : b ≠ 0 := by
    intro h
    exact hy₀ 1 (by simp [hb, h])
  apply hpair (show (0 : Fin 4) ≠ 1 by decide) (a / b)
  change y 0 = C (a / b) * y 1
  rw [ha, hb, ← mul_assoc, ← C_mul, div_mul_cancel₀ a hb₀]

end AbcDConjecture
