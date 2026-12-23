/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Natural logarithm of a finite cardinality

Used to track dimensions and capacities in large circuits.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

/-- Natural logarithm of a finite cardinality; returns zero on empty or infinite types. -/
def logCard (α : Type*) : ℝ := Real.log (Nat.card α)

variable (α β : Type*)

theorem logCard_nonneg : 0 ≤ logCard α := Real.log_natCast_nonneg _

variable {α β}

theorem logCard_fin (n : ℕ) : logCard (Fin n) = Real.log n := by
  rw [logCard, Nat.card_fin]

variable (α β)

theorem logCard_prod [Nonempty α] [Finite α] [Nonempty β] [Finite β] :
    logCard (α × β) = logCard α + logCard β := by
  unfold logCard
  rw [Nat.card_prod, Nat.cast_mul]
  exact Real.log_mul (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr Nat.card_pos).ne'

theorem logCard_fun [Finite α] :
    logCard (α → β) = Nat.card α * logCard β := by
  rw [logCard, Nat.card_fun, Nat.cast_pow, Real.log_pow]
  rfl

theorem logCard_eq_log_fintype_card [Fintype α] :
    logCard α = Real.log (Fintype.card α) := by
  rw [logCard, Nat.card_eq_fintype_card]

end AbcDConjecture.Transcendence
