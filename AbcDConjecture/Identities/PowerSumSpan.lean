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
public import Mathlib.LinearAlgebra.Dimension.Constructions
import AbcDConjecture.Identities.PowerSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-!
# The span of the Browkin–Brzeziński binary forms

Deleting the term indexed by `i = 0` leaves forms whose dehomogenizations have distinct
least exponents. Hence the power-sum identity accounts for every rational linear relation.
-/

open scoped BigOperators

namespace AbcDConjecture

/-- The signed terms of the Browkin–Brzeziński identity: first `x^a` and `y^a`, then
`-γᵢ (xy)^i (x+y)^(a-2i)`, where `a = 2n-3`. -/
public noncomputable def browkinBrzezinskiForms (n : ℕ) (γ : ℕ → ℤ) :
    Fin 2 ⊕ Fin (n - 1) → MvPolynomial (Fin 2) ℚ
  | .inl j => MvPolynomial.X j ^ (2 * n - 3)
  | .inr i => -((γ i : MvPolynomial (Fin 2) ℚ) * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ (i : ℕ) *
      (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (2 * n - 3 - 2 * i))

private theorem independent_of_least_exponents {ι : Type*} (p : ι → Polynomial ℚ)
    (e : ι → ℕ) (he : Function.Injective e)
    (hnz : ∀ i, (p i).coeff (e i) ≠ 0)
    (hzero : ∀ i d, d < e i → (p i).coeff d = 0) : LinearIndependent ℚ p := by
  classical
  rw [linearIndependent_iff']
  intro t c hc j hj
  by_contra hj'
  let s := t.filter fun i ↦ c i ≠ 0
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s e ⟨j, by simp [s, hj, hj']⟩
  have h := congrArg (fun q : Polynomial ℚ ↦ q.coeff (e i)) hc
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_zero] at h
  rw [Finset.sum_eq_single i] at h
  · exact (mul_ne_zero (Finset.mem_filter.mp hi).2 (hnz i)) h
  · intro k hkt hki
    by_cases hk : c k = 0
    · simp [hk]
    · have hlt : e i < e k := lt_of_le_of_ne (hmin k (Finset.mem_filter.mpr ⟨hkt, hk⟩))
        (fun hEq ↦ hki (he hEq.symm))
      simp [hzero k (e i) hlt]
  · exact fun hni ↦ (hni (Finset.mem_filter.mp hi).1).elim

private noncomputable def dehomY : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval fun j ↦ if j = 0 then Polynomial.X else 1

private theorem dehomY_left (n : ℕ) (γ : ℕ → ℤ) (j : Fin 2) :
    dehomY (browkinBrzezinskiForms n γ (.inl j)) =
      if j = 0 then Polynomial.X ^ (2 * n - 3) else 1 := by
  by_cases hj : j = 0 <;> simp [browkinBrzezinskiForms, dehomY, hj]

private theorem dehomY_right_coeff (n : ℕ) (γ : ℕ → ℤ) (i : Fin (n - 1)) (d : ℕ) :
    (dehomY (browkinBrzezinskiForms n γ (.inr i))).coeff d =
      if (i : ℕ) ≤ d then -(γ i : ℚ) *
        ((Polynomial.X + 1 : Polynomial ℚ) ^ (2 * n - 3 - 2 * i)).coeff (d - i) else 0 := by
  have hcast : (γ i : Polynomial ℚ) = Polynomial.C (γ i : ℚ) :=
    (map_intCast (Polynomial.C : ℚ →+* Polynomial ℚ) (γ i)).symm
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [browkinBrzezinskiForms, dehomY, map_neg, map_mul, map_intCast, map_pow, map_add,
    MvPolynomial.aeval_X, ite_true, h10, ite_false, mul_one]
  rw [hcast, Polynomial.coeff_neg, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split <;> simp [neg_mul]

private theorem independent_browkinBrzezinskiForms (n : ℕ) (hn : 2 ≤ n) (γ : ℕ → ℤ)
    (hγ : ∀ i ≤ n - 2, γ i ≠ 0) :
    let j₀ : Fin 2 ⊕ Fin (n - 1) := .inr ⟨0, by omega⟩
    LinearIndependent ℚ (fun j : {j // j ≠ j₀} ↦ browkinBrzezinskiForms n γ j) := by
  let j₀ : Fin 2 ⊕ Fin (n - 1) := .inr ⟨0, by omega⟩
  change LinearIndependent ℚ (fun j : {j // j ≠ j₀} ↦ browkinBrzezinskiForms n γ j)
  let e : Fin 2 ⊕ Fin (n - 1) → ℕ := Sum.elim (fun j ↦ if j = 0 then 2 * n - 3 else 0) Fin.val
  have hpos (i : Fin (n - 1)) (hi : Sum.inr i ≠ j₀) : 0 < (i : ℕ) := by
    by_contra! h
    exact hi (congrArg Sum.inr (Fin.ext (show (i : ℕ) = 0 by omega)))
  have hlt (i : Fin (n - 1)) : (i : ℕ) < 2 * n - 3 := by
    have := i.isLt
    omega
  refine LinearIndependent.of_comp dehomY.toLinearMap
    (independent_of_least_exponents _ (fun j ↦ e j.val) ?_ ?_ ?_)
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ h
    apply Subtype.ext
    change i = j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [e, Sum.elim_inl] at h
        apply congrArg Sum.inl
        split at h <;> split at h <;> omega
      | inr j =>
        have := hpos j hj
        have := hlt j
        simp only [e, Sum.elim_inl, Sum.elim_inr] at h
        split at h <;> omega
    | inr i =>
      cases j with
      | inl j =>
        have := hpos i hi
        have := hlt i
        simp only [e, Sum.elim_inl, Sum.elim_inr] at h
        split at h <;> omega
      | inr j => exact congrArg Sum.inr (Fin.ext h)
  · rintro ⟨i, hi⟩
    change (dehomY (browkinBrzezinskiForms n γ i)).coeff (e i) ≠ 0
    cases i with
    | inl j =>
      rw [dehomY_left]
      by_cases hj : j = 0 <;> simp [e, hj, Polynomial.coeff_X_pow]
    | inr i =>
      have hγi : (γ i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hγ i (by have := i.isLt; omega))
      simpa [e, dehomY_right_coeff, Polynomial.coeff_zero_eq_eval_zero] using hγi
  · rintro ⟨i, hi⟩ d hd
    change (dehomY (browkinBrzezinskiForms n γ i)).coeff d = 0
    cases i with
    | inl j =>
      rw [dehomY_left]
      by_cases hj : j = 0
      · simp only [e, Sum.elim_inl, hj, ite_true] at hd
        simp [hj, Polynomial.coeff_X_pow, ne_of_lt hd]
      · simp [e, hj] at hd
    | inr i =>
      exact (dehomY_right_coeff n γ i d).trans (ite_eq_right (Nat.not_le_of_lt hd))

private theorem span_and_relations_of_delete {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℚ M] (v : ι → M) (j : ι) (hsum : ∑ i, v i = 0)
    (hind : LinearIndependent ℚ (fun i : {i // i ≠ j} ↦ v i)) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range v)) = Fintype.card {i // i ≠ j} ∧
      ∀ c : ι → ℚ, (∑ i, c i • v i = 0) → ∀ i, c i = c j := by
  let w : {i // i ≠ j} → M := fun i ↦ v i
  have hspan : Submodule.span ℚ (Set.range v) = Submodule.span ℚ (Set.range w) := by
    apply le_antisymm _ (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.val, rfl⟩))
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = j
    · subst i
      have heq : v j = -(∑ i, w i) := by
        rw [Fintype.sum_eq_add_sum_subtype_ne v j] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
      rw [heq]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  refine ⟨hspan ▸ finrank_span_eq_card hind, ?_⟩
  intro c hc i
  have hd : ∑ k, (c k - c j) • v k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hc, hsum, smul_zero, sub_zero]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j, sub_self, zero_smul, zero_add] at hd
  by_cases hi : i = j
  · exact congrArg c hi
  · exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hind) _ hd ⟨i, hi⟩)

/-- For nonzero coefficients giving the signed relation, the binary forms span a space of
dimension `n`, and all rational linear relations among them have constant coefficients. -/
public theorem browkinBrzezinskiForms_span (n : ℕ) (hn : 2 ≤ n) (γ : ℕ → ℤ)
    (hγ : ∀ i ≤ n - 2, γ i ≠ 0) (hsum : ∑ j, browkinBrzezinskiForms n γ j = 0) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (browkinBrzezinskiForms n γ))) = n ∧
      ∀ c : (Fin 2 ⊕ Fin (n - 1)) → ℚ, (∑ j, c j • browkinBrzezinskiForms n γ j = 0) →
        ∀ i j, c i = c j := by
  let j₀ : Fin 2 ⊕ Fin (n - 1) := .inr ⟨0, by omega⟩
  obtain ⟨hrank, hrel⟩ := span_and_relations_of_delete (browkinBrzezinskiForms n γ) j₀ hsum
    (independent_browkinBrzezinskiForms n hn γ hγ)
  rw [Fintype.card_subtype_compl (· = j₀), Fintype.card_subtype_eq, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin] at hrank
  exact ⟨by omega, fun c hc i j ↦ (hrel c hc i).trans (hrel c hc j).symm⟩

/-- For every `n ≥ 2` the Browkin–Brzeziński coefficients give `n+1` signed binary forms
summing to zero, spanning a rational space of dimension `n`, with no nonempty proper
subsum equal to zero. -/
public theorem exists_browkin_brzezinski_forms (n : ℕ) (hn : 2 ≤ n) :
    ∃ γ : ℕ → ℤ, (∀ i ≤ n - 2, γ i ≠ 0) ∧ (∑ j, browkinBrzezinskiForms n γ j = 0) ∧
      Module.finrank ℚ (Submodule.span ℚ (Set.range (browkinBrzezinskiForms n γ))) = n ∧
      ∀ s : Finset (Fin 2 ⊕ Fin (n - 1)), s.Nonempty → s ≠ Finset.univ →
        ∑ j ∈ s, browkinBrzezinskiForms n γ j ≠ 0 := by
  obtain ⟨γ, hγ, hid⟩ := exists_browkin_brzezinski_coeffs n hn
  have hsum : ∑ j, browkinBrzezinskiForms n γ j = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [browkinBrzezinskiForms, Finset.sum_neg_distrib]
    let x : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    rw [← Finset.sum_range (fun i ↦ (γ i : MvPolynomial (Fin 2) ℚ) * (x * y) ^ i *
      (x + y) ^ (2 * n - 3 - 2 * i)), ← hid x y, add_neg_cancel]
  obtain ⟨hrank, hrel⟩ := browkinBrzezinskiForms_span n hn γ hγ hsum
  refine ⟨γ, hγ, hsum, hrank, ?_⟩
  intro s hne hproper hz
  obtain ⟨i, hi⟩ := hne
  obtain ⟨j, hj⟩ : ∃ j, j ∉ s := by
    by_contra! h
    exact hproper (Finset.eq_univ_of_forall h)
  let c : (Fin 2 ⊕ Fin (n - 1)) → ℚ := fun k ↦ if k ∈ s then 1 else 0
  have hc : ∑ k, c k • browkinBrzezinskiForms n γ k = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun k _ hk ↦ by simp [c, hk])]
    simpa [c] using hz
  have h := hrel c hc i j
  simp [c, hi, hj] at h

end AbcDConjecture
