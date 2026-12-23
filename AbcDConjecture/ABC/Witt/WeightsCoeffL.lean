/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Witt.Weight
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Weight

/-!
# Taking coefficients in one block of variables

The coefficient of a monomial in the left block inherits the original weight bound,
shifted by the weight of that monomial. It also commutes with substitution in the right block.
-/

public section

namespace AbcDConjecture.ABC.Witt

open MvPolynomial

variable {σ τ υ R S : Type*} [CommSemiring R] [CommSemiring S]

private theorem weight_sumElim {M : Type*} [AddCommMonoid M]
    (w : σ → M) (v : τ → M) (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    Finsupp.weight (Sum.elim w v) (m.sumElim n) = Finsupp.weight w m + Finsupp.weight v n := by
  rw [Finsupp.weight_apply, Finsupp.sum_sumElim]
  rfl

variable (m : σ →₀ ℕ) (n : τ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R)

@[simp] theorem coeff_coeffL :
    (coeffL m f).coeff n = f.coeff (m.sumElim n) :=
  coeff_coeff_sumAlgEquiv_apply_apply_apply R σ τ f m n

theorem mem_support_coeffL :
    n ∈ (coeffL m f).support ↔ m.sumElim n ∈ f.support := by
  rw [mem_support_iff, mem_support_iff, coeff_coeffL]

variable {f} {w : σ → ℝ} {v : τ → ℝ} {d : ℝ}

theorem Deg.coeffL (hf : Deg (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Deg v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [le_sub_iff_add_le', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

theorem Low.coeffL (hf : Low (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Low v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_le_iff_le_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

theorem High.coeffL (hf : High (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    High v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_lt_iff_lt_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

theorem Homog.coeffL (hf : Homog (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Homog v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [eq_sub_iff_add_eq', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

/-! ## Substitution in the right block -/

private theorem hom_coeffL_coeff {F G : Type*}
    [FunLike F (MvPolynomial τ R) S] [RingHomClass F (MvPolynomial τ R) S]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    {φ : F} {ψ : G}
    (hc : ∀ r, ψ (C r) = C (φ (C r)))
    (hl : ∀ i, ψ (X (Sum.inl i)) = X i)
    (hr : ∀ i, ψ (X (Sum.inr i)) = C (φ (X i))) :
    φ (coeffL m f) = (ψ f).coeff m := by
  suffices ψ f = map (φ : MvPolynomial τ R →+* S) (sumAlgEquiv R σ τ f) by
    rw [this, coeff_map]; rfl
  induction f using MvPolynomial.induction_on with
  | C r => rw [hc]; simp
  | add _ _ ih jh => rw [map_add, map_add, map_add, ih, jh]
  | mul_X _ i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    cases i with
    | inl => rw [hl, sumAlgEquiv_X_inl, map_X]
    | inr => rw [hr, sumAlgEquiv_X_inr, map_C]; rfl

variable [Algebra R S]

/-- Evaluation in the right block commutes with extracting a left-block coefficient. -/
theorem aeval_coeffL_coeff (x : τ → S) (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) = (aeval (Sum.elim X (fun i => C (x i))) f).coeff m := by
  apply hom_coeffL_coeff
  · intro r; rw [aeval_C, algebraMap_apply, aeval_C]
  · intro i; rw [aeval_X]; rfl
  · intro i; rw [aeval_X, aeval_X]; rfl

/-- Substitution by polynomials in a fresh right block commutes with coefficient extraction. -/
theorem aeval_coeffL (x : τ → MvPolynomial υ S) (m : σ →₀ ℕ)
    (f : MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) =
      coeffL m (aeval (Sum.elim (X ∘ Sum.inl) (fun i => rename Sum.inr (x i))) f) := by
  let ψ : MvPolynomial (σ ⊕ τ) R →ₐ[R] MvPolynomial (σ ⊕ υ) S :=
    aeval (Sum.elim (X ∘ Sum.inl) (fun i => rename Sum.inr (x i)))
  have hinr (q : MvPolynomial υ S) : sumAlgEquiv S σ υ (rename Sum.inr q) = C q :=
    DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr S σ υ) q
  refine hom_coeffL_coeff m (f := f) (φ := aeval x)
    (ψ := (sumAlgEquiv S σ υ).toRingEquiv.toRingHom.comp ψ.toRingHom) ?_ ?_ ?_
  · intro r
    change sumAlgEquiv S σ υ (ψ (C r)) = C (aeval x (C r))
    rw [show ψ (C r) = rename Sum.inr (aeval x (C r)) by
      simp [ψ, algebraMap_apply], hinr]
  · intro i
    change sumAlgEquiv S σ υ (ψ (X (Sum.inl i))) = X i
    rw [show ψ (X (Sum.inl i)) = X (Sum.inl i) from aeval_X .., sumAlgEquiv_X_inl]
  · intro i
    change sumAlgEquiv S σ υ (ψ (X (Sum.inr i))) = C (aeval x (X i))
    rw [show ψ (X (Sum.inr i)) = rename Sum.inr (x i) from aeval_X .., hinr, aeval_X]

end AbcDConjecture.ABC.Witt
