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
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import AbcDConjecture.Sparse.WidthGeometry.FormWeights
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! # Nonzero coordinates of primitive nondegenerate solutions -/

namespace AbcDConjecture.Sparse

/-- An absent coordinate at a primitive vector with nonzero terms would give an extra grading. -/
public theorem coordinates_ne_zero {n D : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (hf : f.IsHomogeneous D) (hdim : newtonDim f = n - 1)
    (r : Fin n → ℤ) (hprim : Finset.univ.gcd (fun i ↦ (r i).natAbs) = 1)
    (hnz : ∀ e ∈ f.support, MvPolynomial.eval r (MvPolynomial.monomial e (f.coeff e)) ≠ 0) :
    ∀ i, r i ≠ 0 := by
  classical
  intro i hi
  have hcoord (e : Fin n →₀ ℕ) (he : e ∈ f.support) : e i = 0 := by
    by_contra h
    apply hnz e he
    have hz : r i ^ e i = 0 := by rw [hi, zero_pow h]
    rw [MvPolynomial.eval_monomial, Finsupp.prod, Finset.prod_eq_zero (f := fun j ↦ r j ^ e j)
      (Finsupp.mem_support_iff.mpr h) hz, mul_zero]
  have hw : ∃ c : ℤ, ∀ e ∈ f.support, Finsupp.weight (Pi.single i (1 : ℤ)) e = c := by
    exact ⟨0, fun e he ↦ by rw [Finsupp.weight_single_index, hcoord e he, zero_smul]⟩
  obtain ⟨c, hc⟩ := weight_constant_of_homogeneous f hf hdim _ hw
  have hg : Finset.univ.gcd (fun j ↦ (r j).natAbs) ≠ 0 := by simp [hprim]
  obtain ⟨j, _, hj⟩ := Finset.gcd_ne_zero_iff.mp hg
  have hji : j ≠ i := by rintro rfl; simp [hi] at hj
  have hic := hc i
  have hjc := hc j
  simp [hji] at hic hjc
  omega

end AbcDConjecture.Sparse
