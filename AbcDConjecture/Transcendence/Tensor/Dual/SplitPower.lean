/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
# Split powers

Coordinates for the degree-`j` term of `(a+t*b)^{⊗ n}`. These are used for vanishing
to high multiplicity against an integral linear functional.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Tensor.Dual
open Polynomial Finset

section SplitPower
variable {I R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Coefficient of degree `j` in `(a+t*b)^{⊗ n}`. -/
def splitPower (n j : ℕ) (a b : I → R) (i : Fin n → I) : R :=
  (∏ k, (C (a (i k)) + X * C (b (i k)))).coeff j

/-- Coefficient expansion over subsets. -/
lemma coeff_prod_affine [DecidableEq I] (s : Finset I) (a b : I → R) (j : ℕ) :
    (∏ k ∈ s, (C (a k) + X * C (b k))).coeff j =
      ∑ t ∈ s.powersetCard j, (∏ k ∈ t, b k) * ∏ k ∈ s \ t, a k := by
  have h : s.powersetCard j = s.powerset.filter (fun t ↦ j = t.card) := by
    ext; simp [eq_comm]
  simp_rw [add_comm (C _) (X * _)]
  rw [Finset.prod_add, finsetSum_coeff, h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_mul_distrib, prod_const, mul_assoc, ← _root_.map_prod C, ← _root_.map_prod C,
    ← _root_.map_mul C, mul_comm, coeff_C_mul_X_pow]

lemma splitPower_sum (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j, (∏ k ∈ s, b (i k)) * ∏ k ∈ univ \ s, a (i k) :=
  coeff_prod_affine univ (a ∘ i) (b ∘ i) j

lemma splitPower_sum_ite (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j, ∏ k, if k ∈ s then b (i k) else a (i k) := by
  have h (s : Finset (Fin n)) : univ \ s = univ.filter (· ∉ s) := by ext; simp
  simp [splitPower_sum, Finset.prod_ite, h]

lemma map_splitPower (φ : R →+* S) (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    φ (splitPower n j a b i) = splitPower n j (φ ∘ a) (φ ∘ b) i := by
  unfold splitPower
  rw [← coeff_map, Polynomial.map_prod]
  simp

end SplitPower

section SplitDot
variable {I R S : Type*} [Finite I] [CommRing R] [CommRing S] {n : ℕ}

/-- Pair a split power with an integral functional `f`. -/
def splitDot (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) : R :=
  letI := Fintype.ofFinite (Fin n → I)
  ∑ i, (f i : R) * splitPower n j a b i

lemma splitDot_sum [inst : Fintype (Fin n → I)] (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b = ∑ i, (f i : R) * splitPower n j a b i := by
  rw [show inst = Fintype.ofFinite _ from Subsingleton.elim _ _]
  rfl

lemma map_splitDot (φ : R →+* S) (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    φ (splitDot f j a b) = splitDot f j (φ ∘ a) (φ ∘ b) := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, map_sum, map_mul, map_intCast, map_splitPower]

/-- Vanishing to order strictly greater than `θ*n` at `a` in direction `b`. -/
def PairVanishes (f : (Fin n → I) → ℤ) (θ : ℝ) (a b : I → R) : Prop :=
  ∀ j : ℕ, (j : ℝ) ≤ θ * n → splitDot f j a b = 0

namespace PairVanishes
variable {f : (Fin n → I) → ℤ} {θ : ℝ} {a b : I → R}

lemma mono (h : PairVanishes f θ a b) {θ' : ℝ} (h' : θ' ≤ θ) :
    PairVanishes f θ' a b :=
  fun j hj ↦ h j (hj.trans <| mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _))

lemma map (h : PairVanishes f θ a b) (φ : R →+* S) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b) := by
  intro j hj
  rw [← map_splitDot, h j hj, map_zero]

end PairVanishes
end SplitDot

end AbcDConjecture.Transcendence.Tensor.Dual
