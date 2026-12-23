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
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.Sparse.Width.Order
import AbcDConjecture.Sparse.WidthGeometry.CornerMax
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Bounding a power of the radical by a corner product -/

namespace AbcDConjecture.Sparse

open UniqueFactorizationMonoid (radical)

/-- Every prime not dividing the coefficients contributes a full width to a corner term. -/
public theorem corner_radical_bound {n : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (hE : f.support.Nonempty)
    (r : Fin n → ℤ) (hr : ∀ i, r i ≠ 0) (hprim : Finset.univ.gcd (fun i ↦ (r i).natAbs) = 1)
    (g : ℤ) (hg : g ≠ 0) (b : f.support → ℤ) (hb : ∀ e, b e ≠ 0)
    (hs : ∀ e : f.support, MvPolynomial.eval r (MvPolynomial.monomial e.val (f.coeff e.val)) =
      g * b e) :
    radical (∏ e, (b e).natAbs) ^ formWidth f ≤
      (∏ e ∈ f.support, (f.coeff e).natAbs) ^ formWidth f *
        (Finset.univ.sup fun e ↦ (b e).natAbs) ^ cornerCount f := by
  classical
  obtain ⟨J, hJ, hcard, hmax⟩ := exists_corner_max f hE
  have hJE : J ⊆ f.support := fun _ he ↦ ((hJ _).mp he).1
  let S : Finset f.support := J.subtype (· ∈ f.support)
  have hS : S.card = cornerCount f := by
    change (J.subtype (· ∈ f.support)).card = cornerCount f
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun _ he ↦ hJE he), hcard]
  let C := ∏ e ∈ f.support, (f.coeff e).natAbs
  let B := ∏ e, (b e).natAbs
  let Q := ∏ e ∈ S, (b e).natAbs
  let H := Finset.univ.sup fun e ↦ (b e).natAbs
  let W := formWidth f
  have hc (e : f.support) : f.coeff e.val ≠ 0 := MvPolynomial.mem_support_iff.mp e.property
  have hC : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e he ↦ Int.natAbs_ne_zero.mpr (hc ⟨e, he⟩)
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ ↦ Int.natAbs_ne_zero.mpr (hb e)
  have hprimePow (p : ℕ) (hp : p ∈ B.primeFactors) : p ^ W ∣ C ^ W * Q := by
    by_cases hpC : p ∣ C
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpC W) Q
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨e₀, -, he₀⟩ :=
      (hpp.prime.dvd_finsetProd_iff fun e : f.support ↦ (b e).natAbs).mp
        (Nat.dvd_of_mem_primeFactors hp)
    let w : Fin n → ℤ := fun i ↦ ((r i).natAbs.factorization p : ℤ)
    have hord (e : f.support) : Finsupp.weight w e.val =
        (g.natAbs.factorization p : ℤ) + ((b e).natAbs.factorization p : ℤ) := by
      have hpc : ¬ p ∣ (f.coeff e.val).natAbs :=
        fun h ↦ hpC (h.trans (Finset.dvd_prod_of_mem _ e.property))
      simpa only [w, Nat.factorization_eq_zero_of_not_dvd hpc, Nat.cast_zero, zero_add] using
        order_scaled_monomial r hr e.val (hc e) hg (hb e) (hs e) p
    -- Primitivity forces any constant coordinate order to be zero, but `p` divides a term.
    have hw : ¬ ∃ a : ℤ, ∀ i, w i = a := by
      rintro ⟨a, ha⟩
      have ha₀ : a = 0 := by
        by_contra ha₀
        have hd : p ∣ Finset.univ.gcd (fun i ↦ (r i).natAbs) := Finset.dvd_gcd fun i _ ↦
          Nat.dvd_of_factorization_pos (by
            intro hi
            apply ha₀
            simpa only [w, hi, Nat.cast_zero] using (ha i).symm)
        rw [hprim] at hd
        exact hpp.not_dvd_one hd
      have hz : ∀ i, w i = 0 := fun i ↦ (ha i).trans ha₀
      have hzero : Finsupp.weight w e₀.val = 0 := by
        simp [Finsupp.weight_apply, Finsupp.sum, hz]
      have he₀pos := (hpp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr (hb e₀))).mp he₀
      have heq := hord e₀
      omega
    obtain ⟨j, hj, hjmax⟩ := hmax w
    let j' : f.support := ⟨j, hJE hj⟩
    have hj' : j' ∈ S := Finset.mem_subtype.mpr hj
    -- Subtracting two term orders cancels the order of the common scale.
    have hW : W ≤ (b j').natAbs.factorization p := by
      have hwidth : W ≤ weightSpread f.support (Finsupp.weight w) := by
        apply Nat.sInf_le
        exact ⟨w, hw, rfl⟩
      refine hwidth.trans ?_
      apply Finset.sup_le
      intro a ha
      apply Finset.sup_le
      intro d hd
      have hmax' := hjmax a ha
      have hjord := hord j'
      have hdord := hord ⟨d, hd⟩
      change Finsupp.weight w j = _ at hjord
      change Finsupp.weight w d = _ at hdord
      omega
    have hjpow := (hpp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr (hb j'))).mpr hW
    exact dvd_mul_of_dvd_right
      (hjpow.trans (Finset.dvd_prod_of_mem (fun e ↦ (b e).natAbs) hj')) (C ^ W)
  have hdiv : radical B ^ W ∣ C ^ W * Q := by
    rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
    refine Finset.prod_dvd_of_isRelPrime ?_ hprimePow
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      (Nat.coprime_pow_primes W W (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq) hpq)
  have hle : Q ≤ H ^ cornerCount f := by
    rw [← hS, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun e _ ↦
      Finset.le_sup (f := fun e ↦ (b e).natAbs) (Finset.mem_univ e)
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ hC) hQ)) hdiv).trans
    (Nat.mul_le_mul_left _ hle)

end AbcDConjecture.Sparse
