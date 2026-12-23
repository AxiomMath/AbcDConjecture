/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Eff.Tactic
public import Mathlib.Basic.Countable.Defs

/-! # Determinism and countability for representations

A semidecision procedure for equality forces every code to have at
most one possible meaning.
-/

public section
noncomputable section

namespace AbcDConjecture.Transcendence.Effective

universe u v

variable {α : Type u} [ERep α]

lemma exists_EArg_out (r : Part ℕ) : ∃ z : EArg, z.out = r := by
  let e : EProg := ⟨fun _ => r, Partrec.const' _⟩
  exact ⟨e.arg envNil, rfl⟩

lemma deterministic (h : Can (semiEqE α)) {x y : α} {r : Part ℕ}
    (hx : Solves (getE x) r) (hy : Solves (getE y) r) :
    x = y := by
  obtain ⟨_, hf⟩ := h
  obtain ⟨z, rfl⟩ := exists_EArg_out r
  exact (hf x z hx y z hy).mp ((hf x z hx x z hx).mpr rfl)

/-- Uniform existential witness when only the specification varies. -/
lemma find_forall :
    Can (ALL (α : Type u) [ERep α] (β : Sort v) [Nonempty β] (p : β → α → Prop),
      semiEqE α ⟶ₑ (ALL b, FIND a, p b a) ⟶ₑ FIND a, ∀ b, p b a) := by
  eff_intro _ _ _ _ _ hEq alg
  eff_obtain a _ (ha) := alg Classical.ofNonempty
  eff_use a
  · eff
  · intro b
    obtain ⟨a', h, ha'⟩ := alg.unwrap b
    exact deterministic hEq.can ha' ha.unwrap ▸ h

end AbcDConjecture.Transcendence.Effective
