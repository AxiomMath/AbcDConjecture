/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Catalan.UnitFractionSums
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic.Choose

/-! # The gap below a cut for sums of unit fractions -/

public section

namespace AbcDConjecture

/-- Unit fraction sums of fixed length admit no strictly increasing sequence, and the set
of sums below any real cut has a largest member whenever it is nonempty (Lemma 8.1). -/
theorem unitFractionSums_chain_and_max (ι : Type*) [Fintype ι] :
    (¬ ∃ f : ℕ → ℝ, (∀ j, f j ∈ unitFractionSums ι) ∧ StrictMono f) ∧
      ∀ x : ℝ, (unitFractionSums ι ∩ Set.Iio x).Nonempty →
        ∃ θ, IsGreatest (unitFractionSums ι ∩ Set.Iio x) θ := by
  classical
  have hchain : ¬ ∃ f : ℕ → ℝ, (∀ j, f j ∈ unitFractionSums ι) ∧ StrictMono f := by
    rintro ⟨f, hf, hmono⟩
    change ∀ j, ∃ q : ι → ℕ, (∀ i, 0 < q i) ∧ (∑ i, ((q i : ℝ)⁻¹)) = f j at hf
    choose q hpos hsum using hf
    obtain ⟨j, k, hjk, hq⟩ := (Pi.wellQuasiOrderedLE : WellQuasiOrderedLE (ι → ℕ)).wqo q
    apply (hmono hjk).not_ge
    rw [← hsum k, ← hsum j]
    exact Finset.sum_le_sum fun i _ => inv_anti₀ (Nat.cast_pos.mpr (hpos j i))
      (Nat.cast_le.mpr (hq i))
  refine ⟨hchain, ?_⟩
  intro x hne
  by_contra hmax
  let s := unitFractionSums ι ∩ Set.Iio x
  have hs (a : s) : ∃ b : s, (a : ℝ) < b := by
    by_contra h
    refine hmax ⟨a, a.property, ?_⟩
    intro b hb
    exact le_of_not_gt fun hab => h ⟨⟨b, hb⟩, hab⟩
  choose next hnext using hs
  obtain ⟨a, ha⟩ := hne
  let seq : ℕ → s := Nat.rec ⟨a, ha⟩ fun _ b => next b
  exact hchain ⟨fun n => (seq n).val, fun n => (seq n).property.1,
    strictMono_nat_of_lt_succ fun n => hnext (seq n)⟩

end AbcDConjecture
