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
public import AbcDConjecture.Sparse.WidthGeometry.IntegralNormal
public import Mathlib.Algebra.MvPolynomial.Eval
import AbcDConjecture.Sparse.Newton
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Basic

/-! # Rational rescaling for deficient Newton polytopes -/

namespace AbcDConjecture.Sparse

open MvPolynomial

/-- All partial sums supported on one weight level acquire the same rescaling factor. -/
private theorem eval₂_partialForm_rescale {n : ℕ} (f : MvPolynomial (Fin n) ℤ)
    {w : Fin n → ℤ} {c : ℤ} (hw : ∀ e ∈ f.support, Finsupp.weight w e = c)
    (d : ℕ) (r : Fin n → ℚ) {t : ℚ} (ht : t ≠ 0)
    (I : Finset (Fin n →₀ ℕ)) (hI : I ⊆ f.support) :
    eval₂ (Int.castRingHom ℚ) (fun i ↦ (t ^ w i * r i) ^ d) (partialForm f I) =
      t ^ ((d : ℤ) * c) * eval₂ (Int.castRingHom ℚ) (fun i ↦ r i ^ d) (partialForm f I) := by
  have hzpow_sum (s : Finset (Fin n)) (a : Fin n → ℤ) :
      (∏ i ∈ s, t ^ a i) = t ^ (∑ i ∈ s, a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ ht, ih]
  have hprod (e : Fin n →₀ ℕ) :
      (∏ i ∈ e.support, ((t ^ w i) ^ d) ^ e i) = t ^ ((d : ℤ) * Finsupp.weight w e) := by
    calc
      (∏ i ∈ e.support, ((t ^ w i) ^ d) ^ e i) =
          ∏ i ∈ e.support, t ^ ((d : ℤ) * (e i • w i)) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [← pow_mul, ← zpow_natCast, ← zpow_mul]
        simp only [Nat.cast_mul, Int.nsmul_eq_mul]
        ac_rfl
      _ = t ^ ((d : ℤ) * Finsupp.weight w e) := by
        rw [hzpow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  simp only [partialForm, eval₂_sum, eval₂_monomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  -- The factors involving `r i` use only natural powers, so `r i` may vanish.
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, hprod, hw e (hI he)]
  ac_rfl

/-- Rescaling step in Remark 1: an integral normal acts on rational zeros by coordinatewise
powers, preserving the nonvanishing of all nonempty proper partial sums. -/
public theorem exists_rescaling_of_newtonDim_lt {n : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (h : newtonDim f < n) :
    ∃ w : Fin n → ℤ, w ≠ 0 ∧ ∃ c : ℤ, (∀ e ∈ f.support, Finsupp.weight w e = c) ∧
      ∀ d : ℕ, 1 ≤ d → ∀ r : Fin n → ℚ,
        eval₂ (Int.castRingHom ℚ) (fun i ↦ r i ^ d) f = 0 →
        (∀ I, I.Nonempty → I ⊂ f.support →
          eval₂ (Int.castRingHom ℚ) (fun i ↦ r i ^ d) (partialForm f I) ≠ 0) →
        ∀ t : ℚ, t ≠ 0 →
          eval₂ (Int.castRingHom ℚ) (fun i ↦ (t ^ w i * r i) ^ d) f = 0 ∧
          ∀ I, I.Nonempty → I ⊂ f.support →
            eval₂ (Int.castRingHom ℚ) (fun i ↦ (t ^ w i * r i) ^ d) (partialForm f I) ≠ 0 := by
  obtain ⟨w, hw₀, c, hw⟩ := exists_integral_normal f h
  refine ⟨w, hw₀, c, hw, ?_⟩
  intro d _ r hr hpartial t ht
  have hscale := eval₂_partialForm_rescale f hw d r ht
  have hfull : partialForm f f.support = f := support_sum_monomial_coeff f
  constructor
  · have hscaled := hscale f.support (fun _ he ↦ he)
    rwa [hfull, hr, mul_zero] at hscaled
  · intro I hIn hI
    rw [hscale I hI.le]
    exact mul_ne_zero (zpow_ne_zero _ ht) (hpartial I hIn hI)

end AbcDConjecture.Sparse
