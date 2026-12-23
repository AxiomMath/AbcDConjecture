/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Witt.Defs
public import AbcDConjecture.ABC.Witt.Vec
public import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.Degree
public import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.SharedFactors
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul
import AbcDConjecture.ABC.Witt.Weight
import AbcDConjecture.ABC.Witt.WeightsBasic
import AbcDConjecture.Vojta.Geometry.JetCounting.TypicalMonomials
import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.Divisibility
import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.Exponents
import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.FrameSubstitution
import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.SimultaneousTests
import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.Substitution
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Basic

/-!
# An initial nonzero Witt polynomial

Regularity of both frame pullback and share substitution implies divisibility
for all patterns. Counting provides a nonzero polynomial meeting all these tests.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount

open AbcDConjecture.ABC.Witt AbcDConjecture.Vojta.Geometry.Jacobian.Count MvPolynomial

variable {α β K : Type} [Fintype α] [Field K] {m p E : ℕ}
  {c tol : ℝ} {f : WP α (m + 1) K}

/-- Regularity gives a lower weight bound after charging each row by its multiplicity. -/
lemma regular_low (hf : RegularRows p c tol f) (r : α → ℕ) :
    Low (scaledWt p (fun j => r j)) (↑(∑ j, r j) * (c - tol)) f := by
  intro e he
  rw [scaledWt_above, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith only [(abs_le.mp (hf e he j)).1, (Nat.cast_nonneg (e (j, 0)) : (0 : ℝ) ≤ _)]

variable [DecidableEq α] [Fact p.Prime]

/-- Regularity before and after the share substitution forces a large shared base exponent. -/
lemma regular_share (hf : RegularRows p c tol f)
    {i : α} {r : α → ℕ} (h : RegularRows p c tol (share p i r f)) :
    Low (baseWt i) (↑(∑ j, r j) * (c - tol) - (c + tol)) (share p i r f) := by
  intro e he
  have h' := low_share i (regular_low hf r) e he
  simp only [scaledWt_above, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h'
  simp [baseWt, Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [Nat.cast_sum] at h'
  linarith only [h', (abs_le.mp (h e he i)).2]

/-- The order forced by regularity meets the target order for every total multiplicity. -/
@[expose] public def Margin (n s E ρ D c tol : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ((t - 1) / n - t / E + (E + s) * ρ) * D ≤ t * (c - tol) - (c + tol)

variable (M : β → (Matrix α α (W p (m + 1) K))ˣ) {ρ D : ℝ}

lemma target_regular [CharP K p] (hp : E < p)
    (margin : Margin (Fintype.card α) ↑(m + 1) E ρ D c tol) (hc : 0 ≤ c + tol)
    (hw : Deg (wt p) D f)
    (hf : ∀ b, RegularRows p c tol (pull (M b).val f))
    (hs : ∀ b i (r : α → ℕ), (∀ j, r j ≤ E) →
      RegularRows p c tol (share p i r (pull (M b).val f))) :
    IsTarget E M ρ D f := by
  refine ⟨hw, ?_⟩
  intro b r hr σ w hw G Y Δ hG hΔ
  refine Low.mono ?_ (margin _ (Nat.cast_nonneg _))
  by_cases h : ∀ i, r i = 0
  · refine (Low.any hw).mono ?_
    simp [h]
    linarith only [hc]
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hi' : ¬ p ∣ r i := fun hd =>
    hp.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hd).trans (hr i))
  refine stability (k := E + (m + 1)) hi' (regular_share (hf b) (hs b i r hr)) ?_ hw hG ?_
  · intro j; have := hr j; omega
  · rw [Nat.cast_add]
    exact hΔ

def test : β × Option (α × (α → Fin (E + 1))) →
    WP α (m + 1) K →ₐ[K] WP α (m + 1) K
  | (b, none) => pull (M b).val
  | (b, some (i, r)) => (share p i (fun j => r j)).comp (pull (M b).val)

/-- Simultaneous regularity tests yield a nonzero Witt target at the initial scale. -/
public theorem initial [Fintype β] [CharP K p] {k B L : ℕ} (hp : E < p) (hk : 0 < k)
    (hm : m = slots (Fintype.card α) k
      (tests (Fintype.card α) (Fintype.card β) E * L ^ Fintype.card α))
    (hB0 : 0 < B) (hB : m ^ 3 * p ^ m ≤ B)
    (hD : (Fintype.card α : ℝ) * (k + 2) * B ≤ D) (hL : (E + 1) * D < L * B)
    (margin : Margin (Fintype.card α) ↑(m + 1) E ρ D (k * B) B) :
    ∃ f, f ≠ 0 ∧ IsTarget E M ρ D f := by
  refine Exists.elim (count (Nat.zero_le E |>.trans_lt hp) hk ?_ hB0 hB hD hL
    (test (E := E) M) ?_ ?_) ?_
  · rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin]
    exact hm
  · rintro ⟨b, _ | ⟨i, r⟩⟩ f h
    · apply (deg_pull (M b).val h).mono
      exact le_mul_of_one_le_left (le_trans (by positivity) hD) (by simp)
    · rw [test, AlgHom.comp_apply]
      exact wt_share i (fun j => Nat.le_of_lt_succ (r j).isLt) (deg_pull (M b).val h)
  · rintro ⟨b, _ | ⟨i, r⟩⟩ d f h
    · exact en_pull (M b).val h
    · rw [test, AlgHom.comp_apply]
      exact en_share i (fun j => r j) (en_pull (M b).val h)
  · rintro f ⟨hf, hfwt, ht⟩
    refine ⟨f, hf, target_regular M hp margin (by positivity) hfwt
      (fun b => ht (b, none)) (fun b i r hr => ?_)⟩
    simpa only [test, AlgHom.comp_apply] using
      ht (b, some (i, fun j => ⟨r j, Nat.lt_succ_of_le (hr j)⟩))

end AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount
