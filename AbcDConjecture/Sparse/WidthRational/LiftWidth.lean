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
public import AbcDConjecture.Sparse.WidthRational.LiftTerms
import AbcDConjecture.Sparse.WidthRational.Lift
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring.Basic

/-! # Exact scaling of lattice width under power-homogenization -/

namespace AbcDConjecture.Sparse

open scoped BigOperators

private theorem weight_liftExponent {n D d : ℕ} (w : Fin (n + 1) → ℤ)
    (e : Fin n →₀ ℕ) (he : ∑ i, e i ≤ D) :
    Finsupp.weight w (liftExponent D d e) =
      (d : ℤ) * D * w 0 + d * Finsupp.weight (fun i ↦ w i.succ - w 0) e := by
  simp only [Finsupp.weight_eq_sum, Int.nsmul_eq_mul]
  rw [Fin.sum_univ_succ]
  simp only [liftExponent, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.cons_zero,
    Fin.cons_succ, Int.natCast_mul, Int.natCast_sub he, Nat.cast_sum]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

private theorem weightSpread_powerHomogenize {n d : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin n) R) (hd : 0 < d) (w : Fin (n + 1) → ℤ) :
    weightSpread (powerHomogenize d f).support (Finsupp.weight w) =
      d * weightSpread f.support (Finsupp.weight (fun i ↦ w i.succ - w 0)) := by
  classical
  have hsum (e : Fin n →₀ ℕ) (he : e ∈ f.support) : ∑ i, e i ≤ f.totalDegree := by
    rw [← Finsupp.sum_fintype e (fun _ k ↦ k) (fun _ ↦ rfl)]
    exact MvPolynomial.le_totalDegree he
  unfold weightSpread
  rw [(powerHomogenize_terms f hd).2.1, Finset.sup_image, Finset.mul_sup₀]
  refine Finset.sup_congr rfl fun e he ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Finset.sup_image, Finset.mul_sup₀]
  refine Finset.sup_congr rfl fun e' he' ↦ ?_
  simp only [Function.comp_apply, weight_liftExponent w e (hsum e he),
    weight_liftExponent w e' (hsum e' he'), add_sub_add_left_eq_sub, ← mul_sub]
  let t := Finsupp.weight (fun i ↦ w i.succ - w 0) e -
    Finsupp.weight (fun i ↦ w i.succ - w 0) e'
  change ((d : ℤ) * t).toNat = d * t.toNat
  have hd₀ : (0 : ℤ) ≤ d := Int.natCast_nonneg d
  by_cases ht : 0 ≤ t
  · rw [Int.toNat_mul hd₀ ht, Int.toNat_natCast]
  · have ht₀ : t ≤ 0 := le_of_not_ge ht
    rw [Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hd₀ ht₀),
      Int.toNat_of_nonpos ht₀, Nat.mul_zero]

/-- Subtracting the zeroth coordinate identifies admissible weights and scales their spreads. -/
public theorem formWidth_powerHomogenize {n d : ℕ}
    {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin n) R) (hd : 0 < d) :
    formWidth (powerHomogenize d f) = d * polyWidth f := by
  let A : Set ℕ := {z | ∃ u : Fin n → ℤ, u ≠ 0 ∧ weightSpread f.support (Finsupp.weight u) = z}
  let B : Set ℕ := {z | ∃ w : Fin (n + 1) → ℤ, (¬ ∃ a : ℤ, ∀ i, w i = a) ∧
    weightSpread (powerHomogenize d f).support (Finsupp.weight w) = z}
  have himage : B = (fun a ↦ d * a) '' A := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      let u : Fin n → ℤ := fun i ↦ w i.succ - w 0
      have hu : u ≠ 0 := by
        intro hz
        apply hw
        refine ⟨w 0, Fin.forall_iff_succ.mpr ⟨rfl, fun i ↦ ?_⟩⟩
        exact sub_eq_zero.mp (congrFun hz i : w i.succ - w 0 = 0)
      exact ⟨_, ⟨u, hu, rfl⟩, (weightSpread_powerHomogenize f hd w).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      let w : Fin (n + 1) → ℤ := Fin.cons 0 u
      have hw : ¬ ∃ a : ℤ, ∀ i, w i = a := by
        rintro ⟨a, ha⟩
        have h0 : (0 : ℤ) = a := by simpa only [w, Fin.cons_zero] using ha 0
        apply hu
        funext i
        change u i = 0
        simpa only [w, Fin.cons_succ, ← h0] using ha i.succ
      refine ⟨w, hw, ?_⟩
      simpa only [w, Fin.cons_succ, Fin.cons_zero, sub_zero] using
        weightSpread_powerHomogenize f hd w
  change sInf B = d * sInf A
  rw [himage]
  by_cases hA : A.Nonempty
  · have hm : d * sInf A ∈ (fun a ↦ d * a) '' A := ⟨_, Nat.sInf_mem hA, rfl⟩
    refine le_antisymm (Nat.sInf_le hm) (le_csInf ⟨_, hm⟩ ?_)
    rintro _ ⟨a, ha, rfl⟩
    exact Nat.mul_le_mul_left d (Nat.sInf_le ha)
  · rw [Set.not_nonempty_iff_eq_empty.mp hA]
    simp only [Set.image_empty, Nat.sInf_empty, Nat.mul_zero]

end AbcDConjecture.Sparse
