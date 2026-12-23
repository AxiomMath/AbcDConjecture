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
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp

/-! # Substitution in a primitive tuple of binary forms -/

public section

open Polynomial

namespace AbcDConjecture.Plane.Descent

variable {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Evaluation of the degree `n` homogenization of `p`, including its value at infinity. -/
def binaryEval (n : ℕ) (p : Polynomial K) (a b : A) : A :=
  ∑ k ∈ Finset.range (n + 1), algebraMap K A (p.coeff k) * a ^ k * b ^ (n - k)

theorem map_binaryEval {B : Type*} [CommRing B] [Algebra K B] (f : A →ₐ[K] B)
    (n : ℕ) (p : Polynomial K) (a b : A) :
    f (binaryEval n p a b) = binaryEval n p (f a) (f b) := by
  simp [binaryEval]

theorem binaryEval_finite {L : Type*} [Field L] [Algebra K L] {n : ℕ}
    {p : Polynomial K} (hp : p.natDegree ≤ n) (a : L) {b : L} (hb : b ≠ 0) :
    binaryEval n p a b = b ^ n * aeval (a / b) p := by
  rw [binaryEval, aeval_eq_sum_range' (n := n + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := by simpa using hk
  rw [show b ^ n = b ^ k * b ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hk'],
    div_pow, Algebra.smul_def]
  field_simp [hb]

theorem binaryEval_infty (n : ℕ) (p : Polynomial K) (a : A) :
    binaryEval n p a 0 = algebraMap K A (p.coeff n) * a ^ n := by
  rw [binaryEval, Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have : k < n := Nat.lt_of_le_of_ne (by simpa using hk) hkn
    simp [zero_pow (show n - k ≠ 0 by omega)]
  · simp

theorem natDegree_binaryEval_le {d n : ℕ} (p a b : Polynomial K)
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d) :
    (binaryEval n p a b).natDegree ≤ n * d := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hk' : k ≤ n := by simpa using hk
  have ha' : (a ^ k).natDegree ≤ k * d := by
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left _ ha
  have hb' : (b ^ (n - k)).natDegree ≤ (n - k) * d := by
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left _ hb
  rw [← C_eq_algebraMap]
  calc
    (C (p.coeff k) * a ^ k * b ^ (n - k)).natDegree ≤ k * d + (n - k) * d :=
      natDegree_mul_le.trans (Nat.add_le_add
        ((natDegree_mul_le (p := C (p.coeff k))).trans (by simpa using ha')) hb')
    _ = n * d := by rw [← Nat.add_mul, Nat.add_sub_of_le hk']

theorem coeff_binaryEval {d n : ℕ} (p a b : Polynomial K)
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d) :
    (binaryEval n p a b).coeff (n * d) = binaryEval n p (a.coeff d) (b.coeff d) := by
  rw [binaryEval, binaryEval, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := by simpa using hk
  have ha' : (C (p.coeff k) * a ^ k).natDegree ≤ k * d := by
    apply natDegree_mul_le.trans
    simpa [natDegree_pow] using Nat.mul_le_mul_left k ha
  have hb' : (b ^ (n - k)).natDegree ≤ (n - k) * d := by
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left _ hb
  rw [show n * d = k * d + (n - k) * d by rw [← Nat.add_mul, Nat.add_sub_of_le hk'],
    ← C_eq_algebraMap, coeff_mul_add_eq_of_natDegree_le ha' hb',
    coeff_C_mul, coeff_pow_of_natDegree_le ha, coeff_pow_of_natDegree_le hb]
  rfl

variable [Fintype ι]

/-- The points where one of the homogenized coordinates vanishes. -/
@[expose] def projectiveRootSet (p : ι → Polynomial K) : Set (Option K) :=
  {a | ∃ i, a.elim ((p i).natDegree < maxCoordinateDegree p) (fun b ↦ (p i).eval b = 0)}

theorem projectiveRootSet_finite (p : ι → Polynomial K) (hp : ∀ i, p i ≠ 0) :
    (projectiveRootSet p).Finite := by
  classical
  let S := Finset.univ.biUnion (fun i ↦ (p i).roots.toFinset.map Function.Embedding.some)
  refine (S.finite_toSet.insert none).subset ?_
  rintro (_ | a) ⟨i, hi⟩
  · exact Set.mem_insert _ _
  · apply Set.mem_insert_of_mem
    rw [Finset.mem_coe]
    dsimp only [S]
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, Finset.mem_map.mpr
      ⟨a, Multiset.mem_toFinset.mpr ((mem_roots (hp i)).mpr hi), rfl⟩⟩

theorem degree_le_max (p : ι → Polynomial K) (i : ι) :
    (p i).natDegree ≤ maxCoordinateDegree p :=
  Finset.le_sup (f := fun i ↦ (p i).natDegree) (Finset.mem_univ i)

theorem exists_degree_eq_max [Nonempty ι] (p : ι → Polynomial K) :
    ∃ i, (p i).natDegree = maxCoordinateDegree p := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i ↦ (p i).natDegree)
  exact ⟨i, by simpa [Finset.sup'_eq_sup, maxCoordinateDegree] using hi.symm⟩

theorem exists_binaryEval_ne_zero [Nonempty ι] (p : ι → Polynomial K)
    (hp : ∀ i, p i ≠ 0) (hroot : ∀ a : K, ∃ i, (p i).eval a ≠ 0)
    {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) : ∃ i, binaryEval (maxCoordinateDegree p) (p i) a b ≠ 0 := by
  by_cases hb : b = 0
  · subst b
    obtain ⟨i, hi⟩ := exists_degree_eq_max p
    refine ⟨i, ?_⟩
    rw [binaryEval_infty, ← hi, coeff_natDegree]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr (hp i))
      (pow_ne_zero _ (hab.resolve_right (by simp)))
  · obtain ⟨i, hi⟩ := hroot (a / b)
    exact ⟨i, by rw [binaryEval_finite (degree_le_max p i) _ hb, aeval_def, Algebra.algebraMap_self,
      eval₂_id]; exact mul_ne_zero (pow_ne_zero _ hb) hi⟩

theorem mem_projectiveRootSet_iff_binaryEval [DecidableEq K] (p : ι → Polynomial K)
    (hp : ∀ i, p i ≠ 0) {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) :
    (if b = 0 then none else some (a / b)) ∈ projectiveRootSet p ↔
      ∃ i, binaryEval (maxCoordinateDegree p) (p i) a b = 0 := by
  classical
  by_cases hb : b = 0
  · subst b
    rw [ite_eq_left rfl]
    change (∃ i, (p i).natDegree < maxCoordinateDegree p) ↔ _
    refine exists_congr fun i ↦ ?_
    rw [binaryEval_infty, Algebra.algebraMap_self, RingHom.id_apply,
      mul_eq_zero, or_iff_left (pow_ne_zero _ (hab.resolve_right (by simp)))]
    constructor
    · exact coeff_eq_zero_of_natDegree_lt
    · intro hz
      exact lt_of_le_of_ne (degree_le_max p i) (fun he ↦
        leadingCoeff_ne_zero.mpr (hp i) (by simpa [← he] using hz))
  · simp only [ite_eq_right hb, projectiveRootSet, Set.mem_ofPred_eq, Option.elim_some]
    refine exists_congr fun i ↦ ?_
    rw [binaryEval_finite (degree_le_max p i) _ hb, aeval_def, Algebra.algebraMap_self, eval₂_id,
      mul_eq_zero, or_iff_right (pow_ne_zero _ hb)]

end AbcDConjecture.Plane.Descent
