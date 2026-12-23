/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Decoder.GroupDefs
public import AbcDConjecture.LinearAlgebra.Unitriangular.Basic
public import AbcDConjecture.Transcendence.Shared.MvPolynomial.Hasse
public import AbcDConjecture.Vojta.Unbounded.LinearForms.Central.JetIndex
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Defs
import AbcDConjecture.ABC.Decoder.Group
import AbcDConjecture.ABC.Decoder.Root
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# The Taylor-matrix motion

The rows are the Taylor expansions of `F`, followed by all monomials of degree less than `s`
in decreasing degree order. Left multiplication by the inverse Taylor matrix at `t` gives
rows whose Taylor coefficients at `t` are standard basis entries. If each coordinate of
`t' - t` is divisible by `z`, the entries at `t'` in columns of lower degree are divisible
by `z` raised to the degree gap. The first row is treated as having degree `s`: its Taylor
coefficients of degrees less than `s` vanish at `t`.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.Central

open AbcDConjecture.ABC.Decoder AbcDConjecture.LinearAlgebra MvPolynomial

namespace JetIndex

variable {s r d : ℕ} (J : JetIndex s r d)
variable (F : MvPolynomial (Fin r) ℤ)
variable {R A : Type*} [CommRing R] [CommRing A]

/-- The first row polynomial is `F`; subsequent rows are indexed monomials. -/
def row : Fin (d + 1) → MvPolynomial (Fin r) ℤ :=
  Fin.cases F fun i => monomial (J.power i) 1

@[simp] theorem row_zero : J.row F 0 = F := rfl

@[simp] theorem row_succ (i : Fin d) :
    J.row F i.succ = monomial (J.power i) 1 := by simp [row]

/-- Matrix of Taylor coefficients, with column zero reserved for the first basis vector. -/
def motion (t : Fin r → R) : G d R where
  toMatrix := Matrix.of fun i => Fin.cases (if i = 0 then 1 else 0) fun j =>
    eval₂Hom (Int.castRingHom R) t (hasse (J.power j) (J.row F i))
  diag_one := by
    refine Fin.cases (by simp) fun i => ?_
    simp [hasse_monomial]
  below_diag_zero {i j} h := by
    change j < i at h
    cases i using Fin.cases
    · simp at h
    cases j using Fin.cases
    · simp
    simp [hasse_monomial_eq_zero (J.not_power_le (Fin.succ_lt_succ_iff.mp h))]

theorem motion_succ (t : Fin r → R) (i) (j : Fin d) :
    J.motion F t i j.succ =
      eval₂Hom (Int.castRingHom R) t (hasse (J.power j) (J.row F i)) := by
  simp [motion]

theorem map_motion (f : R →+* A) (t : Fin r → R) :
    Unitriangular.map f (J.motion F t) = J.motion F (f ∘ t) := by
  refine Unitriangular.ext_lt fun i => Fin.cases (by simp) fun j _ => ?_
  rw [Unitriangular.map_apply, motion_succ, motion_succ, ← RingHom.comp_apply, comp_eval₂Hom]
  rw [Subsingleton.elim (f.comp (Int.castRingHom R)) (Int.castRingHom A)]
  rfl

/-- Any combination of rows is another Taylor coefficient vector. -/
private theorem linear_combination (g : G d R) (i : Fin (d + 1)) :
    ∃ P : MvPolynomial (Fin r) R, ∀ (t : Fin r → R) (j : Fin d),
      (translate t P).coeff (J.power j) = (g * J.motion F t) i j.succ := by
  refine ⟨∑ k, g i k • map (Int.castRingHom R) (J.row F k), fun t j => ?_⟩
  rw [Unitriangular.mul_apply, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, coeff_smul, coeff_translate, hasse_map, eval_map, motion_succ]
  rfl

/-- Translating a polynomial of high order by a multiple of `z`. -/
private theorem dvd_coeff_translate {n : ℕ} {P : MvPolynomial (Fin r) R}
    (ord : ∀ u ∈ P.support, n ≤ u.degree)
    {v : Fin r → R} {z : R} (hv : ∀ i, z ∣ v i) (u : Multi r) :
    z ^ (n - u.degree) ∣ (translate v P).coeff u := by
  rw [coeff_translate, (hasse u P).as_sum, map_sum]
  refine Finset.dvd_sum fun m hm => ?_
  have hdeg : n - u.degree ≤ m.degree := by
    rw [Nat.sub_le_iff_le_add, ← map_add]
    exact ord _ (mem_support_of_mem_support_hasse hm)
  rw [eval_monomial]
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow z hdeg).trans
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow_of_dvd (hv i) _

theorem dvd_motion {t t' : Fin r → R} {z : R} (ht : ∀ k, z ∣ t' k - t k)
    (i j : Fin (d + 1)) :
    z ^ ((J.wt j).val - (J.wt i).val) ∣ ((J.motion F t)⁻¹ * J.motion F t') i j := by
  obtain ⟨P, hP⟩ := J.linear_combination F (J.motion F t)⁻¹ i
  have ord : ∀ u ∈ (translate t P).support, s - (J.wt i).val ≤ u.degree := by
    intro u hu
    by_contra! hsmall
    obtain ⟨k, rfl⟩ := J.cover u (by omega)
    have hne : i ≠ k.succ := by
      rintro rfl
      rw [J.val_wt_succ] at hsmall
      omega
    rw [mem_support_iff] at hu
    change (translate t P).coeff (J.power k) ≠ 0 at hu
    rw [hP, inv_mul_cancel, Unitriangular.one_apply_ne hne] at hu
    exact hu rfl
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    rw [← hP, J.val_wt_succ, Nat.sub_right_comm]
    have step := dvd_coeff_translate (v := t' - t) ord ht (J.power j)
    rwa [translate_translate, sub_add_cancel] at step

/-- Adding a polynomial with prescribed constant jet adds only to the central entry. -/
theorem motion_add [NeZero d] (t : Fin r → R)
    {f : MvPolynomial (Fin r) ℤ} {y : R}
    (h : ∀ u : Multi r, u.degree < s →
      eval₂Hom (Int.castRingHom R) t (hasse u f) = if u = 0 then y else 0) :
    J.motion (F + f) t = J.motion F t * central d y := by
  apply entry_ext
  rintro ⟨i, j, hij⟩
  cases j using Fin.cases with
  | zero => simp at hij
  | succ j =>
    rw [entry_mul_central]
    simp only [entry, motion_succ]
    cases i using Fin.cases with
    | zero =>
      rw [row_zero, row_zero, map_add, map_add, h _ (J.lt _)]
      simp [J.power_eq_zero_iff, Root.ext_iff, eq_comm (a := j.succ)]
    | succ i =>
      simp [Root.ext_iff, Ne.symm (Fin.succ_ne_zero i)]

theorem degree_row (i) {D : ℕ} (hD : s ≤ D) (hF : totalDegree F ≤ D) :
    (J.row F i).totalDegree ≤ D := by
  cases i using Fin.cases with
  | zero => exact hF
  | succ i =>
    rw [row_succ]
    exact (totalDegree_monomial_le ..).trans ((J.lt _).le.trans hD)

end JetIndex

end AbcDConjecture.Vojta.Unbounded.LinearForms.Central
