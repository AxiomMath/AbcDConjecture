/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring

/-! # A fixed prime at which an integral polynomial has roots to every precision -/

namespace AbcDConjecture.Arithmetic

open Polynomial

/-- Clear the denominators of a rational polynomial using a single nonzero integer multiplier. -/
private theorem exists_integral_multiple (P : ℚ[X]) :
    ∃ A : ℤ[X], ∃ b : ℤ, b ≠ 0 ∧ A.map (Int.castRingHom ℚ) = C (b : ℚ) * P := by
  obtain ⟨b, hb, hA⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) P, b,
    nonZeroDivisors.coe_ne_zero ⟨b, hb⟩, ?_⟩
  change _ = (b : ℤ) • P at hA
  simpa only [Algebra.smul_def, Polynomial.algebraMap_apply, algebraMap_int_eq,
    Int.coe_castRingHom] using hA

/-- Clear denominators in the Bézout identity over the rationals. -/
private theorem integral_bezout (f : ℤ[X]) (hs : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ A B : ℤ[X], ∃ b : ℤ, b ≠ 0 ∧ A * f + B * f.derivative = C b := by
  obtain ⟨P, Q, h⟩ := (separable_def' _).mp hs
  obtain ⟨A, b, hb, hA⟩ := exists_integral_multiple P
  obtain ⟨B, c, hc, hB⟩ := exists_integral_multiple Q
  refine ⟨C c * A, C b * B, c * b, mul_ne_zero hc hb, ?_⟩
  apply Polynomial.map_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
    hA, hB, ← derivative_map, C_mul]
  calc
    _ = C (c : ℚ) * C (b : ℚ) * (P * f.map (Int.castRingHom ℚ) +
        Q * (f.map (Int.castRingHom ℚ)).derivative) := by ring
    _ = _ := by rw [h, mul_one]

/-- Schur's argument gives a prime divisor of a value of `f` avoiding any prescribed `b ≠ 0`. -/
private theorem exists_prime_dvd_eval (f : ℤ[X]) (hd : 0 < f.natDegree) (b : ℤ) (hb : b ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ b ∧ ∃ a : ℤ, (p : ℤ) ∣ f.eval a := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hd
  obtain ⟨c, hc⟩ := (finite_setOfPred_isRoot hf).exists_notMem
  change f.eval c ≠ 0 at hc
  have hg : f - C (f.eval c) ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he, natDegree_C] at hd
    exact (Nat.lt_irrefl _) hd
  -- The factor 3 makes the normalized value congruent to 1 modulo 3, so it cannot be −1.
  let g : ℤ → ℤ := fun t => c + 3 * b * f.eval c * t
  have hinj : Function.Injective g := by
    intro x y hxy
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by decide) hb) hc) (add_left_cancel hxy)
  obtain ⟨t, ht⟩ := ((finite_setOfPred_isRoot hg).preimage hinj.injOn).exists_notMem
  have ht' : f.eval (g t) ≠ f.eval c := by
    intro he
    apply ht
    change (f - C (f.eval c)).eval (g t) = 0
    simp [he]
  obtain ⟨w, hw⟩ := f.evalSubFactor (g t) c
  let v : ℤ := 1 + 3 * (b * t * w)
  have hv : f.eval (g t) = f.eval c * v := calc
    _ = f.eval c + w * (g t - c) := by omega
    _ = _ := by dsimp [g, v]; ring
  have hv1 : v ≠ 1 := by
    intro hv1
    apply ht'
    simp [hv, hv1]
  have hvAbs : v.natAbs ≠ 1 := by
    dsimp [v] at hv1 ⊢
    omega
  obtain ⟨p, hp, hpv⟩ := Nat.exists_prime_and_dvd hvAbs
  have hpv' : (p : ℤ) ∣ v := Int.natCast_dvd.mpr hpv
  refine ⟨p, hp, ?_, g t, ?_⟩
  · intro hpb
    have hdiff : (p : ℤ) ∣ v - 1 := by
      refine hpb.trans ⟨3 * t * w, ?_⟩
      dsimp [v]
      ring
    have hp1 : (p : ℤ) ∣ 1 := by simpa using dvd_sub hpv' hdiff
    exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd.mp hp1))
  · rw [hv]
    exact dvd_mul_of_dvd_right hpv' _

/-- A nonconstant separable polynomial has integral roots modulo all powers of a fixed prime. -/
public theorem exists_prime_tower (f : Polynomial ℤ)
    (hd : 0 < f.natDegree) (hs : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ p : ℕ, p.Prime ∧ ∀ k : ℕ, ∃ a : ℤ, (p : ℤ) ^ k ∣ f.eval a := by
  obtain ⟨A, B, b, hb, hbez⟩ := integral_bezout f hs
  obtain ⟨p, hp, hpb, a₁, ha₁⟩ := exists_prime_dvd_eval f hd b hb
  have lift (k : ℕ) (hk : 1 ≤ k) (a : ℤ) (ha : (p : ℤ) ^ k ∣ f.eval a) :
      ∃ a' : ℤ, (p : ℤ) ^ (k + 1) ∣ f.eval a' := by
    have hroot : (p : ℤ) ∣ f.eval a := by
      simpa only [pow_one] using (pow_dvd_pow (p : ℤ) hk).trans ha
    have he := congrArg (fun q : ℤ[X] => q.eval a) hbez
    simp only [eval_add, eval_mul, eval_C] at he
    -- A common root of `f` and `f'` modulo `p` would force `p ∣ b`.
    have hder : ¬ (p : ℤ) ∣ f.derivative.eval a := by
      intro h
      apply hpb
      rw [← he]
      exact dvd_add (dvd_mul_of_dvd_right hroot _) (dvd_mul_of_dvd_right h _)
    obtain ⟨r, s, hrs⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hder
    obtain ⟨v, hv⟩ := ha
    -- Use the Bézout coefficient `s` as the inverse of the derivative modulo `p`.
    let h := -(s * v)
    have hlin : v + f.derivative.eval a * h = (p : ℤ) * (r * v) := calc
      _ = v * (1 - s * f.derivative.eval a) := by dsimp [h]; ring
      _ = _ := by rw [← hrs]; ring
    obtain ⟨w, hw⟩ := f.binomExpansion a ((p : ℤ) ^ k * h)
    refine ⟨a + (p : ℤ) ^ k * h, ?_⟩
    rw [hw, hv]
    calc
      _ ∣ (p : ℤ) ^ k * (v + f.derivative.eval a * h) + w * ((p : ℤ) ^ k * h) ^ 2 := by
        rw [hlin]
        apply dvd_add
        · rw [pow_succ, ← mul_assoc]
          exact dvd_mul_right _ _
        · rw [mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
      _ = _ := by ring
  refine ⟨p, hp, ?_⟩
  intro k
  cases k with
  | zero => exact ⟨0, by simp⟩
  | succ k =>
    induction k with
    | zero => exact ⟨a₁, by simpa only [Nat.zero_add, pow_one] using ha₁⟩
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      exact lift (k + 1) (by omega) a ha

end AbcDConjecture.Arithmetic
