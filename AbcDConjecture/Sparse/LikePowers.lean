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
public import AbcDConjecture.Sparse.WidthRational.Points
public import AbcDConjecture.Arithmetic.Rs
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Choose.Basic
import AbcDConjecture.Sparse.Simplex
import AbcDConjecture.Sparse.Affine
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Fintype.Card

/-! # Remark 2: the threshold for signed like powers -/

namespace AbcDConjecture.Sparse

open MvPolynomial

/-- Remark 2. Signed like powers attain the simplex criterion, with the same numerical
threshold as the varying-exponent finiteness corollary. -/
public theorem affine_like_powers_width {n D : ℕ} (hn : 2 ≤ n)
    (hD : 0 < D) (s : Fin (n + 1) → ℤˣ) :
    let f : MvPolynomial (Fin n) ℤ := C (s 0 : ℤ) + ∑ i : Fin n, C (s i.succ : ℤ) * X i ^ D
    f.support = insert 0 (Finset.univ.image fun i : Fin n ↦ Finsupp.single i D) ∧
      f.support.card = n + 1 ∧ newtonDim f = n ∧ cornerCount f = n + 1 ∧ polyWidth f = D ∧
      (n + 1) * n.choose 2 = 3 * (n + 1).choose 3 ∧
      (cornerCount f * (f.support.card - 1).choose 2 < polyWidth f ↔ 3 * (n + 1).choose 3 < D) ∧
      (3 * (n + 1).choose 3 < D → (rationalPowerPoints f 1).Finite) ∧
      {p : (Fin (n + 1) → ℤ) × ℕ | 3 * (n + 1).choose 3 < p.2 ∧ (∀ i, p.1 i ≠ 0) ∧
        Finset.univ.gcd (fun i ↦ (p.1 i).natAbs) = 1 ∧ ∃ e : Fin (n + 1) → ℤˣ,
          (∑ i, (e i : ℤ) * p.1 i ^ p.2) = 0 ∧
          NoVanishingSubsum Finset.univ (fun i ↦ (e i : ℤ) * p.1 i ^ p.2)}.Finite := by
  intro f
  have hinj : Function.Injective (fun i : Fin n ↦ Finsupp.single i D) :=
    Finsupp.single_left_injective hD.ne'
  have hne (i : Fin n) : Finsupp.single i D ≠ 0 := Finsupp.single_ne_zero.mpr hD.ne'
  have hcoeff (d : Fin n →₀ ℕ) : f.coeff d = (if d = 0 then (s 0 : ℤ) else 0) +
      ∑ i : Fin n, if Finsupp.single i D = d then (s i.succ : ℤ) else 0 := by
    change coeffAddMonoidHom d (_ + _) = _
    simp only [map_add, coeffAddMonoidHom_apply, C_mul_X_pow_eq_monomial, coeff_C, coeff_sum,
      coeff_monomial, eq_comm]
  have h0 : 0 ∈ f.support := by
    have hsum : (∑ i : Fin n, if Finsupp.single i D = 0 then (s i.succ : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right (hne i)
    rw [mem_support_iff, hcoeff, hsum, ite_eq_left rfl, add_zero]
    exact Units.ne_zero (s 0)
  have hp (i : Fin n) : Finsupp.single i D ∈ f.support := by
    rw [mem_support_iff, hcoeff, ite_eq_right (hne i), zero_add,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i), ite_eq_left rfl]
    · exact Units.ne_zero (s i.succ)
    · intro j _ hj
      exact ite_eq_right fun h ↦ hj (hinj h)
  have hsupport : f.support = insert 0 (Finset.univ.image fun i : Fin n ↦ Finsupp.single i D) := by
    ext d
    rw [Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hd
      by_contra hm
      apply (mem_support_iff.mp hd)
      rw [hcoeff, ite_eq_right (fun h ↦ hm (Or.inl h)), zero_add]
      exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ hm (Or.inr ⟨i, Finset.mem_univ i, h⟩)
    · rintro (rfl | ⟨i, _, rfl⟩)
      · exact h0
      · exact hp i
  have hz : (0 : Fin n →₀ ℕ) ∉ Finset.univ.image (fun i : Fin n ↦ Finsupp.single i D) := by
    rw [Finset.mem_image]
    exact fun ⟨i, _, hi⟩ ↦ hne i hi
  have hcard : f.support.card = n + 1 := by
    rw [hsupport, Finset.card_insert_of_notMem hz, Finset.card_image_of_injective _ hinj,
      Finset.card_fin]
  have hn' : 0 < n := by omega
  have hsum (i : Fin n) : (Finsupp.single i D).sum (fun _ e ↦ e) = D :=
    Finsupp.sum_single_index rfl
  have hdeg : f.totalDegree = D := by
    apply le_antisymm
    · rw [totalDegree, Finset.sup_le_iff, hsupport]
      intro d hd
      rw [Finset.mem_insert, Finset.mem_image] at hd
      rcases hd with rfl | ⟨i, _, rfl⟩
      · simp
      · rw [hsum]
    · simpa only [hsum] using le_totalDegree (hp ⟨0, hn'⟩)
  obtain ⟨_, hdim, hcorners, hwidth, hcriterion⟩ := affine_pure_powers_width hn' hD f hdeg h0 hp
  have hchoose : (n + 1) * n.choose 2 = 3 * (n + 1).choose 3 :=
    (Nat.add_one_mul_choose_eq n 2).trans (Nat.mul_comm _ _)
  have hcriterion' := hcriterion.trans (by rw [hcard, Nat.add_sub_cancel, hchoose] :
    (n + 1) * (f.support.card - 1).choose 2 < D ↔ 3 * (n + 1).choose 3 < D)
  refine ⟨hsupport, hcard, hdim, hcorners, hwidth, hchoose, hcriterion', ?_, ?_⟩
  · intro hDlarge
    have hm : 3 ≤ f.support.card := by omega
    simpa only [rationalPowerPoints, pow_one] using
      finite_affine_sparse_zeros f hm hdim (hcriterion'.mpr hDlarge)
  · simpa only [hchoose] using finite_signedPowers_of_large_exponent n hn

end AbcDConjecture.Sparse
