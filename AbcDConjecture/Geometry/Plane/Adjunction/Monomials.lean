/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Option
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Ring

/-! # Independent monomials on a diagonal affine chart -/

public section

open MvPolynomial

namespace AbcDConjecture.Plane.Adjunction

private theorem diagonal_rename_injective {K σ : Type*} [Field K] [Fintype σ] (d : σ)
    (a : σ → K) (c : K) {n : ℕ} (hn : 0 < n) (ha : a d ≠ 0) :
    let I : Ideal (MvPolynomial σ K) := Ideal.span {C c + ∑ i, C (a i) * X i ^ n}
    Function.Injective ((Ideal.Quotient.mkₐ K I).comp
      (rename (Subtype.val : {i : σ // i ≠ d} → σ))) := by
  classical
  let τ := {i : σ // i ≠ d}
  let e : MvPolynomial σ K ≃ₐ[K] Polynomial (MvPolynomial τ K) :=
    (renameEquiv K (Equiv.optionSubtypeNe d).symm).trans (optionEquivLeft K τ)
  let f : MvPolynomial σ K := C c + ∑ i, C (a i) * X i ^ n
  have hc (b : K) : e (C b) = Polynomial.C (C b) := by
    simp [e, optionEquivLeft_C]
  have hx : e (X d) = Polynomial.X := by simp [e]
  have hx' (i : τ) : e (X (i : σ)) = Polynomial.C (X i) := by
    simp [e, Equiv.optionSubtypeNe_symm_of_ne i.property]
  have he (p : MvPolynomial τ K) : e (rename Subtype.val p) = Polynomial.C p := by
    let C' : MvPolynomial τ K →ₐ[K] Polynomial (MvPolynomial τ K) :=
      IsScalarTower.toAlgHom K (MvPolynomial τ K) _
    have h : e.toAlgHom.comp (rename Subtype.val) = C' := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, rename_X]
      exact hx' i
    exact DFunLike.congr_fun h p
  have hrest : ∃ q : MvPolynomial τ K,
      Polynomial.C q = e (C c) + ∑ i ∈ Finset.univ.erase d, e (C (a i) * X i ^ n) := by
    change _ ∈ (Polynomial.C : MvPolynomial τ K →+* _).range
    apply Subring.add_mem _
    · rw [hc]
      exact RingHom.mem_range_self _ _
    · apply Subring.sum_mem
      intro i hi
      have hi' := Finset.ne_of_mem_erase hi
      rw [map_mul, map_pow, hc, hx' (⟨i, hi'⟩ : τ), ← map_pow, ← map_mul]
      exact RingHom.mem_range_self _ _
  obtain ⟨q, hq⟩ := hrest
  have hdeg : (e f).natDegree = n := by
    have hf : e f = Polynomial.C (C (a d)) * Polynomial.X ^ n + Polynomial.C q := by
      simp only [f, map_add, map_sum]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ d), ← add_assoc, ← hq,
        map_mul, map_pow, hc, hx, add_comm]
    rw [hf, Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_C_mul_X_pow]
    · exact ha ∘ MvPolynomial.C_eq_zero.mp
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X_pow]
      · exact hn
      · exact ha ∘ MvPolynomial.C_eq_zero.mp
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  change Ideal.Quotient.mk (Ideal.span {f}) (rename Subtype.val p) = 0 at hp
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp)
  have hmul := congrArg e hg
  rw [he, map_mul] at hmul
  by_cases hg' : e g = 0
  · rw [hg', mul_zero] at hmul
    exact Polynomial.C_eq_zero.mp hmul
  · have hf' : e f ≠ 0 := by
      intro he0
      simp [he0] at hdeg
      omega
    have hdeg' := congrArg Polynomial.natDegree hmul
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hf' hg', hdeg] at hdeg'
    omega

/-- The triangular set of exponent pairs of nonnegative total degree at most `D`. -/
abbrev MonomialIndex (D : ℕ) := Σ d : Fin (D + 1), Fin ((d : ℕ) + 1)

/-- The two exponents, in the order of the variables. -/
def exponents {D : ℕ} (i : MonomialIndex D) : ℕ × ℕ := (i.2.val, i.1.val - i.2.val)

/-- The exponents determine the index uniquely. -/
theorem exponents_injective {D : ℕ} : Function.Injective (@exponents D) := by
  rintro ⟨d, j⟩ ⟨d', j'⟩ h
  have hj := congrArg Prod.fst h
  have hk := congrArg Prod.snd h
  change j.val = j'.val at hj
  change d.val - j.val = d'.val - j'.val at hk
  have h₁ := j.isLt
  have h₂ := j'.isLt
  obtain rfl : d = d' := Fin.ext (by omega)
  obtain rfl : j = j' := Fin.ext hj
  rfl

/-- The total degree fits in the required homogeneous degree. -/
theorem exponents_sum_le {D : ℕ} (i : MonomialIndex D) :
    (exponents i).1 + (exponents i).2 ≤ D := by
  have := i.1.isLt
  have := i.2.isLt
  simp only [exponents]
  omega

/-- There are `(D + 1) * (D + 2) / 2` monomials in the triangle. -/
theorem two_mul_card_monomialIndex (D : ℕ) :
    2 * Fintype.card (MonomialIndex D) = (D + 1) * (D + 2) := by
  simp only [MonomialIndex, Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun d : ℕ ↦ d + 1), Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [mul_comm 2, add_mul, Finset.sum_range_id_mul_two]
  simp
  ring

/-- The two-variable monomials remain independent modulo the diagonal equation: the omitted
variable occurs in the equation with nonzero top coefficient and positive degree. -/
theorem diagonal_monomials_independent {K σ : Type*} [Field K] [Fintype σ] {d i j : σ}
    (hid : i ≠ d) (hjd : j ≠ d) (hij : i ≠ j) (a : σ → K) (c : K) {n : ℕ}
    (hn : 0 < n) (ha : a d ≠ 0) (D : ℕ) :
    let I : Ideal (MvPolynomial σ K) := Ideal.span {C c + ∑ k, C (a k) * X k ^ n}
    LinearIndependent K (fun v : MonomialIndex D ↦ Ideal.Quotient.mk I
      (X i ^ (exponents v).1 * X j ^ (exponents v).2)) := by
  classical
  let τ := {k : σ // k ≠ d}
  let i' : τ := ⟨i, hid⟩
  let j' : τ := ⟨j, hjd⟩
  have hij' : i' ≠ j' := fun h ↦ hij (congrArg Subtype.val h)
  let m (v : MonomialIndex D) : τ →₀ ℕ :=
    Finsupp.single i' (exponents v).1 + Finsupp.single j' (exponents v).2
  have hm : Function.Injective m := by
    intro u v h
    apply exponents_injective
    apply Prod.ext
    · simpa [m, Finsupp.single_eq_of_ne hij'] using DFunLike.congr_fun h i'
    · simpa [m, Finsupp.single_eq_of_ne hij'.symm] using DFunLike.congr_fun h j'
  have hmon (v : MonomialIndex D) :
      X i' ^ (exponents v).1 * X j' ^ (exponents v).2 = (basisMonomials τ K) (m v) := by
    simp [coe_basisMonomials, m, X_pow_eq_monomial]
  let I : Ideal (MvPolynomial σ K) := Ideal.span {C c + ∑ k, C (a k) * X k ^ n}
  let φ := (Ideal.Quotient.mkₐ K I).comp (rename (Subtype.val : τ → σ))
  have h := ((basisMonomials τ K).linearIndependent.comp m hm).map' φ.toLinearMap
    (LinearMap.ker_eq_bot.mpr (diagonal_rename_injective d a c hn ha))
  convert h using 1
  funext v
  change Ideal.Quotient.mk I (X i ^ _ * X j ^ _) = φ ((basisMonomials τ K) (m v))
  rw [← hmon]
  simp [φ, i', j', Ideal.Quotient.mkₐ_eq_mk]

end AbcDConjecture.Plane.Adjunction
