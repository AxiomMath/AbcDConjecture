/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.WidthRational.Corollary
public import AbcDConjecture.Sparse.WidthRational.FermatTriangle
import AbcDConjecture.Sparse.Newton
import AbcDConjecture.Sparse.Partial
import AbcDConjecture.Sparse.WidthRational.Points
import AbcDConjecture.Sparse.WidthRational.Polynomials
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Set.Finite.Basic

/-! # Unrestricted finiteness for the affine Fermat equation -/

namespace AbcDConjecture.Sparse

open MvPolynomial

/-- A Fermat solution off both axes has no vanishing nonempty proper partial sum. -/
private theorem fermatLine_mem_rationalPowerPoints {d : ℕ} {r : Fin 2 → ℚ}
    (hcard : fermatLine.support.card = 3) (hr : ∀ i, r i ≠ 0)
    (h : r 0 ^ d + r 1 ^ d = 1) : r ∈ rationalPowerPoints fermatLine d := by
  classical
  have heval : eval₂ (Int.castRingHom ℚ) (fun i ↦ r i ^ d) fermatLine = 0 := by
    simpa [fermatLine, eval₂_sub, sub_eq_zero] using h
  refine ⟨heval, ?_⟩
  intro I hI hproper
  let term (a : Fin 2 →₀ ℕ) : ℚ :=
    eval₂ (Int.castRingHom ℚ) (fun i ↦ r i ^ d) (monomial a (fermatLine.coeff a))
  have hterm (a) (ha : a ∈ fermatLine.support) : term a ≠ 0 := by
    simp only [term, eval₂_monomial]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (mem_support_iff.mp ha))
      (Finsupp.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (pow_ne_zero _ (hr i)))
  have hsingle (J : Finset (Fin 2 →₀ ℕ)) (hJ : J ⊆ fermatLine.support) (hj : J.card = 1) :
      (∑ a ∈ J, term a) ≠ 0 := by
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hj
    simpa only [Finset.sum_singleton] using hterm a (hJ (Finset.mem_singleton_self a))
  simp only [partialForm, eval₂_sum]
  change (∑ a ∈ I, term a) ≠ 0
  have hpos := hI.card_pos
  have hlt := Finset.card_lt_card hproper
  have hsub := hproper.subset
  by_cases hIsingle : I.card = 1
  · exact hsingle I hsub hIsingle
  -- A two-term sum is the negative of its singleton complement.
  have hcompl : (fermatLine.support \ I).card = 1 := by
    have hcards := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have htotal : (∑ a ∈ fermatLine.support, term a) = 0 := by
    rw [eval₂_eq] at heval
    simpa only [term, eval₂_monomial, Finsupp.prod] using heval
  intro hzero
  have hsum := Finset.sum_sdiff (f := term) hsub
  rw [hzero, add_zero, htotal] at hsum
  exact hsingle _ Finset.sdiff_subset hcompl hsum

/-- Fermat example in Remark 3: the unit-width triangle gives finitely many rational Fermat
pairs, including axis points. -/
public theorem finite_fermat_pairs :
    fermatLine.support.card = 3 ∧ newtonDim fermatLine = 2 ∧ cornerCount fermatLine = 3 ∧
    polyWidth fermatLine = 1 ∧
    ∀ d : ℕ, 4 ≤ d → {p : ℚ × ℚ | p.1 ^ d + p.2 ^ d = 1}.Finite := by
  obtain ⟨hcard, hdim, hcorners, hwidth⟩ := fermatLine_invariants
  refine ⟨hcard, hdim, hcorners, hwidth, ?_⟩
  intro d hd
  have hdpos : 0 < d := by omega
  have hfinite := (finite_rationalPowerPoints fermatLine hcard.ge hdim).2 d (by
    rw [hcorners, hcard]
    change 3 < d
    omega)
  have hoff := hfinite.image (fun r ↦ (r 0, r 1))
  have hroots : {x : ℚ | x ^ d = 1}.Finite := by
    rw [← Polynomial.nthRootsFinset_toSet hdpos]
    exact Finset.finite_toSet _
  have hyAxis := hroots.image (fun b ↦ ((0 : ℚ), b))
  have hxAxis := hroots.image (fun a ↦ (a, (0 : ℚ)))
  refine (hoff.union (hyAxis.union hxAxis)).subset ?_
  rintro ⟨a, b⟩ hp
  change a ^ d + b ^ d = 1 at hp
  by_cases ha : a = 0
  · subst a
    exact Or.inr (Or.inl ⟨b, by simpa [zero_pow hdpos.ne'] using hp, rfl⟩)
  by_cases hb : b = 0
  · subst b
    exact Or.inr (Or.inr ⟨a, by simpa [zero_pow hdpos.ne'] using hp, rfl⟩)
  let r : Fin 2 → ℚ := ![a, b]
  have hr (i : Fin 2) : r i ≠ 0 := by
    by_cases hi : i = 0
    · rw [hi]
      exact ha
    · rw [Fin.eq_one_of_ne_zero i hi]
      exact hb
  exact Or.inl ⟨r, fermatLine_mem_rationalPowerPoints hcard hr hp, rfl⟩

end AbcDConjecture.Sparse
