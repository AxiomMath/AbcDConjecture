/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Extended.Layers.GoodTropical
public import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.DivisorHeight
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.LocalSlopes
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.TropicalExpressions
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.WeakRiemannRoch
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Order
import Mathlib.Order.Filter.Finite

/-! # Good-prime contact orders for Theorem 2 -/

namespace AbcDConjecture.Extended

open Transcendence (qbar)
open Transcendence.Arith Filter
open Vojta.Unbounded.Four Vojta.Unbounded.Four.CurveHeight

private lemma good_tropical_finite {F ι : Type} [Field F] [Algebra qbar F] [IsCurve qbar F]
    [Finite ι] (X : Set F) (hX : IntermediateField.adjoin qbar X = ⊤)
    {D : ι → Divisor qbar F} {L : ι → Place qbar F → Emb qbar → ℝ}
    (hL : ∀ i, Tropical (D i) (L i)) :
    ∃ B : ℕ, ∀ᶠ Q : Place qbar F in cofinite,
      (∀ f ∈ X, Q.res f ∈ (⊥ : IntermediateField ℚ qbar)) →
      ∀ (p : Nat.Primes) (v : Emb qbar), B < p.val → v.base = some p → ∀ i,
        (∃ z : ℤ, L i Q v = (z : ℝ) * Real.log p.val) ∧ (D i ≤ 0 → L i Q v ≤ 0) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose B hB using fun i ↦ good_tropical X hX (hL i)
  refine ⟨Finset.univ.sup B, ?_⟩
  filter_upwards [eventually_all.mpr hB] with Q hQ hrat p v hp hv i
  exact hQ i hrat p v ((Finset.le_sup (Finset.mem_univ i)).trans_lt hp) hv

/-- In the local calculation for Theorem 2, at most one detector in a finite set is active at a
good prime. Its integral contact multiplicity computes every evaluation whose zeros and poles lie
in that set. -/
public theorem contact_expansion {F ι : Type} [Field F]
    [Algebra qbar F] [IsCurve qbar F] [Finite ι] (X : Set F)
    (hX : IntermediateField.adjoin qbar X = ⊤) (f : ι → F) (hf : ∀ i, f i ≠ 0)
    (U : Finset (Place qbar F)) (hU : ∀ i, (divs (k := qbar) (f i)).support ⊆ U) :
    ∃ B : ℕ, ∀ᶠ Q : Place qbar F in cofinite,
      (∀ z ∈ X, Q.res z ∈ (⊥ : IntermediateField ℚ qbar)) →
      ∀ (p : Nat.Primes) (v : Emb qbar), B < p.val → v.base = some p →
        (∀ R ∈ U, ∃ k : ℕ, detector R Q v = (k : ℝ) * Real.log p.val) ∧
        (∀ R ∈ U, ∀ R' ∈ U, R ≠ R' → min (detector R Q v) (detector R' Q v) = 0) ∧
        ∀ i, ld (f i) Q v = -∑ R ∈ U, (R.ord (f i) : ℝ) * detector R Q v := by
  classical
  let : DivisorTheory.{0, 0} qbar := FunctionField.divisorTheory
  let : RiemannRochBounds.{0, 0} qbar := FunctionField.weakRR
  let point (R : Place qbar F) : Divisor qbar F := Finsupp.single R 1
  have ht (R : Place qbar F) : Tropical (point R) (detector R) := by
    convert loc_tropical (point R) using 1
    funext Q
    dsimp only [point]
    rw [loc, Finsupp.liftAddHom_apply_single]
    exact (one_smul ℤ (detector R Q)).symm
  have hd (i : ι) : Tropical 0 (ld (k := qbar) (f i) - fun Q ↦ loc Q (-divs (f i))) := by
    simpa only [sub_self] using (Tropical.of_ne_zero (k := qbar) (hf i)).sub
      (loc_tropical (-divs (f i)))
  -- The finite family consists of the detectors, their pairwise minima, and both signs
  -- of the difference between each logarithm and the local height with the same slope.
  let I := (↑U : Type) ⊕ ((↑U : Type) × (↑U : Type)) ⊕ (ι × Bool)
  let terms : I → Σ D : Divisor qbar F, {L : Place qbar F → Emb qbar → ℝ // Tropical D L}
    | .inl R => ⟨_, _, ht R⟩
    | .inr (.inl (R, S)) => ⟨_, _, (ht R).inf (ht S)⟩
    | .inr (.inr (i, false)) => ⟨_, _, hd i⟩
    | .inr (.inr (i, true)) => ⟨0, _, by simpa only [neg_zero] using (hd i).neg⟩
  obtain ⟨B, hB⟩ := good_tropical_finite X hX (fun j : I ↦ (terms j).2.property)
  refine ⟨B, ?_⟩
  filter_upwards [hB] with Q hQ hrat p v hp hv
  have hgood := hQ hrat p v hp hv
  have hn (R : Place qbar F) : 0 ≤ detector R Q v := le_max_left _ _
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨z, hz⟩ : ∃ z : ℤ, detector R Q v = (z : ℝ) * Real.log p.val :=
      (hgood (.inl ⟨R, hR⟩)).1
    have hlog : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.prop.one_lt)
    have hz₀ : (0 : ℝ) ≤ z := (mul_nonneg_iff_of_pos_right hlog).mp (hz ▸ hn R)
    have hz₁ : 0 ≤ z := by exact_mod_cast hz₀
    have hcast : (z.toNat : ℝ) = (z : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz₁]
    exact ⟨z.toNat, hz.trans (congrArg (· * Real.log p.val) hcast.symm)⟩
  · intro R hR S hS hRS
    have hzero : point R ⊓ point S = 0 := by
      apply Finsupp.ext
      intro P
      simp only [point, Finsupp.inf_apply, Finsupp.zero_apply]
      by_cases hPR : P = R
      · subst P
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hRS, inf_eq_right.mpr zero_le_one]
      · rw [Finsupp.single_eq_of_ne hPR]
        apply inf_eq_left.mpr
        by_cases hPS : P = S
        · subst P
          simp
        · simp [Finsupp.single_eq_of_ne hPS]
    have hmin : min (detector R Q v) (detector S Q v) ≤ 0 :=
      (hgood (.inr (.inl (⟨R, hR⟩, ⟨S, hS⟩)))).2 hzero.le
    exact le_antisymm hmin (le_min (hn R) (hn S))
  · intro i
    have hle : ld (f i) Q v - loc Q (-divs (f i)) v ≤ 0 :=
      (hgood (.inr (.inr (i, false)))).2 le_rfl
    have hge : -(ld (f i) Q v - loc Q (-divs (f i)) v) ≤ 0 :=
      (hgood (.inr (.inr (i, true)))).2 le_rfl
    have he := sub_eq_zero.mp (le_antisymm hle (neg_nonpos.mp hge))
    rw [he, map_neg, Pi.neg_apply]
    congr 1
    rw [loc, Finsupp.liftAddHom_apply]
    change (Finsupp.sum (divs (f i)) fun R n ↦ n • detector R Q) v = _
    rw [Finsupp.sum_of_support_subset _ (hU i) _ (by simp)]
    simp only [Finset.sum_apply, Pi.smul_apply, divs_apply]
    simp only [zsmul_eq_mul]

end AbcDConjecture.Extended
