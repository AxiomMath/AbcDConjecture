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
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import AbcDConjecture.Sparse.Width.Order
import AbcDConjecture.Sparse.WidthGeometry.FormWeights
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Prime.Defs

/-! # Recovery of absolute coordinates from the normalized terms -/

namespace AbcDConjecture.Sparse

/-- Primitive tuples producing proportional evaluated terms have the same absolute values. -/
public theorem same_normalized_terms_natAbs {n D : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (hf : f.IsHomogeneous D) (hdim : newtonDim f = n - 1)
    (r s : Fin n → ℤ) (hr : ∀ i, r i ≠ 0) (hs : ∀ i, s i ≠ 0)
    (hpr : Finset.univ.gcd (fun i ↦ (r i).natAbs) = 1)
    (hps : Finset.univ.gcd (fun i ↦ (s i).natAbs) = 1)
    (g h : ℤ) (hg : g ≠ 0) (hh : h ≠ 0) (b : f.support → ℤ) (hb : ∀ e, b e ≠ 0)
    (hbr : ∀ e : f.support, MvPolynomial.eval r (MvPolynomial.monomial e.val (f.coeff e.val)) =
      g * b e)
    (hbs : ∀ e : f.support, MvPolynomial.eval s (MvPolynomial.monomial e.val (f.coeff e.val)) =
      h * b e) : ∀ i, (r i).natAbs = (s i).natAbs := by
  intro i
  apply Nat.eq_of_factorization_eq (by simpa using hr i) (by simpa using hs i)
  intro p
  by_cases hp : p.Prime
  · let w (j : Fin n) : ℤ := (r j).natAbs.factorization p - (s j).natAbs.factorization p
    have hw : ∃ c : ℤ, ∀ e ∈ f.support, Finsupp.weight w e = c := by
      refine ⟨(g.natAbs.factorization p : ℤ) - h.natAbs.factorization p, ?_⟩
      intro e he
      let es : f.support := ⟨e, he⟩
      have hc := MvPolynomial.mem_support_iff.mp he
      have hor := order_scaled_monomial r hr e hc hg (hb es) (hbr es) p
      have hos := order_scaled_monomial s hs e hc hh (hb es) (hbs es) p
      simp only [Finsupp.weight_apply] at hor hos
      simp only [w, Finsupp.weight_apply, nsmul_sub, Finsupp.sum_sub]
      omega
    obtain ⟨a, ha⟩ := weight_constant_of_homogeneous f hf hdim w hw
    have exists_order_zero (t : Fin n → ℤ) (ht : Finset.univ.gcd (fun j ↦ (t j).natAbs) = 1) :
        ∃ j, (t j).natAbs.factorization p = 0 := by
      have hnot : ¬ ∀ j, p ∣ (t j).natAbs := by
        intro hdiv
        apply hp.not_dvd_one
        rw [← ht]
        exact Finset.dvd_gcd fun j _ ↦ hdiv j
      obtain ⟨j, hj⟩ := not_forall.mp hnot
      exact ⟨j, Nat.factorization_eq_zero_of_not_dvd hj⟩
    obtain ⟨j, hj⟩ := exists_order_zero r hpr
    obtain ⟨k, hk⟩ := exists_order_zero s hps
    simp only [w] at ha
    have haj := ha j
    have hak := ha k
    have hai := ha i
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

end AbcDConjecture.Sparse
