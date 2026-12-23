/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Cost.Bonus
public import AbcDConjecture.ABC.Cost.FocusDefs
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Abstract
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Defs
public import AbcDConjecture.Transcendence.Tensor.Flat.Defs
public import AbcDConjecture.Transcendence.Tensor.Layout
public import AbcDConjecture.Transcendence.Tensor.Price
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Insert
import AbcDConjecture.ABC.Cost.MarkedTensor
import AbcDConjecture.ExtendedRiemannHypothesis.Price.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Blocks of the ideal output

The matching tensor splits into blocks indexed by the distinguished position. Each block is
supported on its own tag at A, M, and T, and a local reindexing recovers the product of the
distinguished factor with the remaining undistinguished factors. The partial direct sum
bonus then bounds the price of the complete matching tensor from below.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.ABC.Cost.Focus

open AbcDConjecture.Transcendence.Tensor

variable {K S X : Type} {n : ℕ} {A M T : S} {L : Layout S X}

/-- The part of the matching tensor with distinguished position `j`. -/
def block [CommMonoidWithZero K] (U C : X → K) (j : Fin n) (y : FocusIdx n X) : K :=
  if y.1.1 = j then focus n U C y else 0

lemma blocks [CommSemiring K] (U C : X → K) :
    focus n U C = ∑ j, block U C j := by
  funext y
  rw [Finset.sum_apply, Fintype.sum_eq_single y.1.1]
  · exact (ite_eq_left rfl).symm
  · intro i hi
    exact ite_eq_right hi.symm

lemma block_ne [CommMonoidWithZero K] {U C : X → K} {j : Fin n} {y : FocusIdx n X}
    (h : block U C j y ≠ 0) :
    y.1.1 = j ∧ y.2.1 = j ∧ y.2.2 = j := by
  rw [block, focus] at h
  split at h
  · rename_i e
    subst j
    split at h
    · exact ⟨rfl, by assumption⟩
    · exact (h rfl).elim
  · exact (h rfl).elim

/-- Distinct position blocks have disjoint supports at each tagged site. -/
lemma isBlock [DecidableEq S] [CommMonoidWithZero K] (U C : X → K) :
    ∀ a ∈ ({A, M, T} : Finset S), ∀ i j y z, (focal L M A T n).rel a y z →
      block U C i y ≠ 0 → block U C j z ≠ 0 → i = j := by
  intro a ha i j y z hyz hy hz
  rcases block_ne hy with ⟨my, ay, ty⟩
  rcases block_ne hz with ⟨mz, az, tz⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · rw [← ay, ← az]
    exact hyz.2.1 rfl
  · rw [← my, ← mz]
    exact hyz.1.1 rfl
  · rw [← ty, ← tz]
    exact hyz.2.2 rfl

/-- Insert the distinguished factor at position `j` and tag it at all three sites. -/
def atTag (j : Fin (n + 1)) (z : (Fin n → X) × X) : FocusIdx (n + 1) X :=
  ((j, j.insertNth z.2 z.1), j, j)

lemma atTag_local (j : Fin (n + 1)) :
    ((L.pow n).prod L).Local (focal L M A T (n + 1)) (atTag j) := by
  intro a z z' h
  refine ⟨⟨fun _ => rfl, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  intro i
  cases i using j.succAboveCases
  · simpa only [atTag, Fin.insertNth_apply_same] using h.2
  · rename_i t
    simpa only [atTag, Fin.insertNth_apply_succAbove] using h.1 t

lemma atTag_get [CommMonoidWithZero K] (U C : X → K) (j : Fin (n + 1)) (z : (Fin n → X) × X) :
    tmul (tpow U n) C z = block U C j (atTag j z) := by
  simp only [tmul_apply, block, atTag, focus, ↓reduceIte, and_self, markedTensor]
  rw [Fin.prod_univ_succAbove _ j]
  simp [Fin.succAbove_ne, mul_comm]

end AbcDConjecture.ABC.Cost.Focus

namespace AbcDConjecture.ABC.Cost

open AbcDConjecture.ExtendedRiemannHypothesis AbcDConjecture.Transcendence.Tensor
open Focus

/-- The matching tensor captures the price bonus at the three sites before attaching
the packet wire. -/
theorem focus_lower
    {K X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
    (P : PlanePrice v)
    {A M T : Plane} {s : Finset Plane} (hb : Bonus s {A, M, T})
    (n : ℕ) {L : Layout Plane X} (hs : (focal L M A T (n + 1)).supp ⊆ s)
    {U C : X → K} {u c : ℝ} (hu : P.val L U = ↑u) (hc : (↑c : WithBot ℝ) ≤ P.val L C) :
    ((n * u + c + Flat.width {A, M, T} * Real.log (n + 1) : ℝ) : WithBot ℝ) ≤
      P.val (focal L M A T (n + 1)) (focus (n + 1) U C) := by
  have gain (j : Fin (n + 1)) :
      ((n * u + c : ℝ) : WithBot ℝ) ≤
        P.val (focal L M A T (n + 1)) (block U C j) := by
    apply le_trans _ (P.toFlexPrice.val_le_of_pull (atTag_local j) (atTag_get U C j))
    rw [P.toFlexPrice.val_tmul, P.toFlexPrice.val_tpow, hu, WithBot.coe_add,
      ← nsmul_eq_mul, WithBot.coe_nsmul]
    exact add_le_add le_rfl hc
  rw [blocks]
  have hblock : IsBlock {A, M, T} (focal L M A T (n + 1)) (block U C) := isBlock U C
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hb P hs hblock gain

end AbcDConjecture.ABC.Cost
