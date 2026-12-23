/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Data.Finsupp.Weight

/-!
# Tracking monomials under polynomial substitution

`MvPolynomial.mem_support_bind₁_rel`: Any output monomial lifts to an input monomial to which
it is related, for any relation respecting addition and relating each variable to each
monomial in its image. `mem_support_bind₁_le` and `mem_support_bind₁_eq` specialize to weights.
-/

public section

namespace MvPolynomial

variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]

lemma eq_of_mem_support_monomial {d e : σ →₀ ℕ} {a : R}
    (h : e ∈ (monomial d a).support) : e = d :=
  Finset.mem_singleton.mp (support_monomial_subset h)

lemma eq_zero_of_mem_support_C {a : R} {e : σ →₀ ℕ}
    (h : e ∈ (C a).support) : e = 0 :=
  eq_of_mem_support_monomial h

lemma mem_support_sum {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∑ i ∈ s, p i).support) : ∃ i ∈ s, e ∈ (p i).support := by
  classical
  exact Finset.mem_biUnion.mp (support_sum h)

lemma mem_support_mul {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p * q).support) :
    ∃ d ∈ p.support, ∃ d' ∈ q.support, d + d' = e := by
  classical
  exact Finset.mem_add.mp (support_mul p q h)

/-- Add one variable at a time. -/
@[elab_as_elim]
theorem _root_.Finsupp.induction_single_one {motive : (σ →₀ ℕ) → Prop} (d : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (d : σ →₀ ℕ) (i : σ), motive d → motive (d + Finsupp.single i 1)) :
    motive d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h

lemma mem_support_eval₂Hom_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {φ : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S}
    (hφ : ∀ a, ∀ e ∈ (φ a).support, r 0 e)
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (eval₂Hom φ x p).support) :
    ∃ d ∈ p.support, r d e := by
  rw [p.as_sum, map_sum] at h
  obtain ⟨d, hd, h⟩ := mem_support_sum h
  refine ⟨d, hd, ?_⟩
  revert h
  clear hd h
  generalize AddMonoidAlgebra.coeff p d = a
  induction d using Finsupp.induction_single_one generalizing e with
  | zero =>
    change e ∈ (eval₂Hom φ x (C a)).support → _
    rw [eval₂Hom_C]
    exact hφ _ _
  | step d i ih =>
    rw [monomial_add_single, pow_one, map_mul, eval₂Hom_X']
    intro h
    obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := mem_support_mul h
    exact hadd (ih h₁) (hx i _ h₂)

/-- Lift an output monomial to a related input monomial. -/
lemma mem_support_bind₁_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, r d e :=
  mem_support_eval₂Hom_rel (φ := C) r hadd
    (fun _ _ he => by rw [eq_zero_of_mem_support_C he]; exact h0) hx h

section Weight

variable {M : Type*} [AddCommMonoid M]
    (a : (σ →₀ ℕ) →+ M) (b : (τ →₀ ℕ) →+ M)
    {x : σ → MvPolynomial τ R}
    {p : MvPolynomial σ R} {e : τ →₀ ℕ}

lemma mem_support_bind₁_eq
    (hx : ∀ i, ∀ e ∈ (x i).support, b e = a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e = a d :=
  mem_support_bind₁_rel (fun d e => b e = a d) (by simp)
    (fun h h' => by rw [map_add, h, h', map_add]) hx h

lemma mem_support_bind₁_le [Preorder M] [IsOrderedAddMonoid M]
    (hx : ∀ i, ∀ e ∈ (x i).support, b e ≤ a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e ≤ a d :=
  mem_support_bind₁_rel (fun d e => b e ≤ a d) (by simp)
    (fun h h' => by rw [map_add, map_add]; exact add_le_add h h') hx h

end Weight

lemma totalDegree_le_iff {p : MvPolynomial σ R} {n : ℕ} :
    p.totalDegree ≤ n ↔ ∀ d ∈ p.support, d.degree ≤ n :=
  Finset.sup_le_iff

lemma totalDegree_bind₁_le {x : σ → MvPolynomial τ R} {n : ℕ}
    (hx : ∀ i, (x i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (bind₁ x p).totalDegree ≤ p.totalDegree * n := by
  refine totalDegree_le_iff.mpr fun e he => ?_
  obtain ⟨d, hd, hb⟩ := mem_support_bind₁_rel (fun d e => e.degree ≤ d.degree * n)
    (by simp) (fun h h' => by rw [map_add, map_add, add_mul]; exact add_le_add h h')
    (fun i e h => by simpa using (show e.degree ≤ n from (le_totalDegree h).trans (hx i))) he
  exact hb.trans (Nat.mul_le_mul_right n (le_totalDegree hd))

end MvPolynomial
