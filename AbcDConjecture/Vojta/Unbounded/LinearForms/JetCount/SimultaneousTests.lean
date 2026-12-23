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
public import AbcDConjecture.ABC.Witt.Weight
public import AbcDConjecture.Vojta.Geometry.JetCounting.TypicalMonomials
public import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.Concentration
public import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.Degree
public import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.Exponents
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import AbcDConjecture.ABC.Count.Main
import AbcDConjecture.ABC.Witt.Bounds
import AbcDConjecture.ABC.Witt.WeightsSupport
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Basic

/-!
# Counting simultaneous tests

Count the eligible input monomials and the atypical output coefficient positions, including
powers in the base slots. The former outnumber the latter across all tests, so a homogeneous
linear system can enforce the vanishing of every atypical output coefficient.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount

open AbcDConjecture.ABC.Witt AbcDConjecture.Vojta.Geometry.Jacobian.Count MvPolynomial

variable {α K : Type} [Fintype α] [Field K] {m p k B L : ℕ}

/-- Every monomial has positive-slot weight in each row within `tol` of `center`. -/
def RegularRows (p : ℕ) (center tol : ℝ) (f : WP α (m + 1) K) : Prop :=
  OnSupp (fun e => ∀ i, |rowWt p i (above e) - center| ≤ tol) f

/-- A nonzero bounded-weight polynomial can be made regular after every test. -/
theorem count {ι : Type} [Fintype ι] {D D' : ℝ} (hp : 0 < p) (hk : 0 < k)
    (hm : m = slots (Fintype.card α) k (Fintype.card ι * L ^ Fintype.card α))
    (hB0 : 0 < B) (hB : m ^ 3 * p ^ m ≤ B)
    (hD : (Fintype.card α : ℝ) * (k + 2) * B ≤ D) (hD' : D' < L * B)
    (test : ι → WP α (m + 1) K →ₐ[K] WP α (m + 1) K)
    (hwt : ∀ i {f}, Deg (wt p) D f → Deg (wt p) D' (test i f))
    (hen : ∀ i {d f}, Deg (en p) d f → Deg (en p) d (test i f)) :
    ∃ f, f ≠ 0 ∧ Deg (wt p) D f ∧ ∀ i, RegularRows p (k * B) B (test i f) := by
  obtain ⟨cut, ok, bad, hc, hcut, hok⟩ := grid hp hk hm hB
  obtain ⟨U, hcu, hu⟩ := box ok B
  obtain ⟨V, hcv, hv⟩ := box bad (L * B)
  have hcard : Fintype.card (ι × V) < U.card := by
    rw [Fintype.card_prod, Fintype.card_coe, hcv, hcu, mul_pow,
      ← mul_assoc bad.card, ← mul_assoc, mul_comm bad.card, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hc (by positivity)
  let ℓ : ι × V → WP α (m + 1) K →ₗ[K] K := fun (i, e) =>
    (lcoeff K e.val).comp (test i).toLinearMap
  obtain ⟨f, hf, hsupp, hkill⟩ := AbcDConjecture.ABC.Count.solve hcard ℓ
  have hfwt : Deg (wt p) D f := by
    intro e he
    obtain ⟨he', hb⟩ := (hu e).mp (hsupp he)
    rw [wt_above]
    calc
      _ ≤ ∑ _ : α, ((k : ℝ) + 2) * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h : (e (i, 0) : ℝ) < B := Nat.cast_lt.mpr (hb i)
        linarith only [h, (abs_le.mp (hok _ he' i)).2]
      _ ≤ D := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        exact hD
  have hfen : Deg (en p) cut f := by
    intro e he
    rw [en_above, hcut]
    exact Or.inl ((hu e).mp (hsupp he)).1
  refine ⟨f, hf, hfwt, fun i e he => ?_⟩
  have he' : Finsupp.weight (en p) e ≤ cut := hen i hfen e he
  rw [en_above, hcut] at he'
  rcases he' with h | h
  · exact hok _ h
  · have hev : e ∈ V := by
      refine (hv e).mpr ⟨h, fun j => ?_⟩
      have h' := ((nsmul_le_weight (wt_nonneg p) e (j, 0)).trans
        (hwt i hfwt e he)).trans_lt hD'
      rw [wt, Fin.val_zero, pow_zero, nsmul_eq_mul, mul_one] at h'
      exact_mod_cast h'
    exact (mem_support_iff.mp he (hkill (i, ⟨e, hev⟩))).elim

end AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount
