/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Int.NatAbs

/-! # The order of a scaled monomial -/

namespace AbcDConjecture.Sparse

/-- Orders of nonzero integral coordinates enter the order of a monomial by its exponent weight. -/
public theorem order_scaled_monomial {ι : Type*}
    (r : ι → ℤ) (hr : ∀ i, r i ≠ 0) (e : ι →₀ ℕ) {c g b : ℤ}
    (hc : c ≠ 0) (hg : g ≠ 0) (hb : b ≠ 0)
    (h : MvPolynomial.eval r (MvPolynomial.monomial e c) = g * b) (p : ℕ) :
    (c.natAbs.factorization p : ℤ) + Finsupp.weight (fun i ↦ ((r i).natAbs.factorization p : ℤ)) e =
      (g.natAbs.factorization p : ℤ) + (b.natAbs.factorization p : ℤ) := by
  classical
  let m (i : ι) := (r i).natAbs ^ e i
  have hm (i : ι) : m i ≠ 0 := pow_ne_zero _ (Int.natAbs_ne_zero.mpr (hr i))
  have hprod : (∏ i ∈ e.support, r i ^ e i).natAbs = ∏ i ∈ e.support, m i := by
    change Int.natAbsHom (∏ i ∈ e.support, r i ^ e i) = _
    simp [m]
  have heq : c.natAbs * (∏ i ∈ e.support, m i) = g.natAbs * b.natAbs := by
    simpa only [MvPolynomial.eval_monomial, Finsupp.prod, Int.natAbs_mul, hprod] using
      congrArg Int.natAbs h
  have hfac := congrArg (fun z : ℕ ↦ z.factorization p) heq
  simp only [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hc)
    (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hm i)),
    Nat.factorization_mul (Int.natAbs_ne_zero.mpr hg) (Int.natAbs_ne_zero.mpr hb),
    Finsupp.add_apply, Nat.factorization_prod_apply (fun i _ ↦ hm i), m, Nat.factorization_pow,
    Finsupp.smul_apply, nsmul_eq_mul] at hfac
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  exact_mod_cast hfac

end AbcDConjecture.Sparse
