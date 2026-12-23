/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Shared.MvPolynomial.Hasse
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Power divisibility of low Taylor coefficients

A Taylor coefficient of order `n` of a product can receive positive-degree contributions from at
most `n` factors. Thus a factor `g ^ b` in the original polynomial contributes `g ^ (b - n)` to the
coefficient. The divisibilities hold simultaneously for several factors, without requiring
coprimality, and specialize to Hasse derivatives.
-/

public section

namespace AbcDConjecture.ABC.Residual

open MvPolynomial

variable {R σ ι : Type*} [CommSemiring R]

/-- Taking a coefficient of degree `d` in `g^b` can cost at most `d` copies
of the constant coefficient of `g`. -/
theorem dvd_coeff_pow (g : MvPolynomial σ R) (b : ℕ) (k : σ →₀ ℕ) :
    constantCoeff g ^ (b - k.degree) ∣ (g ^ b).coeff k := by
  classical
  induction b generalizing k with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, coeff_mul]
    apply Finset.dvd_sum
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = k := Finset.mem_antidiagonal.mp hij
    rw [map_add]
    by_cases hj : j = 0
    · subst j
      rw [map_zero, ← constantCoeff_eq]
      have hm := mul_dvd_mul (ih i) (dvd_refl (constantCoeff g))
      rw [← pow_succ] at hm
      exact dvd_trans (pow_dvd_pow _ (by omega)) hm
    · have hj' : j.degree ≠ 0 := mt j.degree_eq_zero_iff.mp hj
      exact dvd_trans (pow_dvd_pow _ (by omega)) (dvd_mul_of_dvd_left (ih i) _)

/-- Simultaneous version of `dvd_coeff_pow`. Applies to a product of powers
times an arbitrary polynomial, with no coprimality assumptions. -/
theorem dvd_coeff_prod_pow_mul (s : Finset ι) (g : ι → MvPolynomial σ R)
    (b : ι → ℕ) (r : MvPolynomial σ R) (k : σ →₀ ℕ) {n : ℕ} (hk : k.degree ≤ n) :
    (∏ i ∈ s, constantCoeff (g i) ^ (b i - n)) ∣ ((∏ i ∈ s, g i ^ b i) * r).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_assoc, coeff_mul]
    apply Finset.dvd_sum
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = k := Finset.mem_antidiagonal.mp hij
    rw [map_add] at hk
    exact mul_dvd_mul
      (dvd_trans (pow_dvd_pow _ (by omega)) (dvd_coeff_pow _ _ i))
      (ih j (by omega))

/-- The factors left after taking a Hasse derivative through order `n`. -/
theorem dvd_hasse_prod_pow_mul (s : Finset ι) (g : ι → MvPolynomial σ R)
    (b : ι → ℕ) (r : MvPolynomial σ R) (k : σ →₀ ℕ) {n : ℕ} (hk : k.degree ≤ n) :
    (∏ i ∈ s, g i ^ (b i - n)) ∣ hasse k ((∏ i ∈ s, g i ^ b i) * r) := by
  simp only [← coeff_hasseSeries, map_mul, map_prod, map_pow]
  simpa only [constantCoeff_eq, coeff_hasseSeries, hasse_zero, LinearMap.id_coe, id_eq]
    using dvd_coeff_prod_pow_mul s (fun i => hasseSeries (g i)) b (hasseSeries r) k hk

end AbcDConjecture.ABC.Residual
