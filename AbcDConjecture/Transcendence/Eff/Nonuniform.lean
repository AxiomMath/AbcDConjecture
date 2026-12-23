/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Eff.Finite
public import AbcDConjecture.Transcendence.Eff.MoreData

/-!
# Nonuniform reasoning on `Can` tasks

Some lemmas to prove that data are representable, or to reason from
representability. These are mostly not algorithms!
-/

public section

namespace AbcDConjecture.Transcendence.Effective

universe u v

variable {A B : ETask} {α : Sort u}

lemma can_ensureE_iff {p : Prop} : Can (ensureE p A) ↔ p ∧ Can A := by
  exact ⟨fun ⟨_, hp, ha⟩ => ⟨hp, _, ha⟩, fun ⟨hp, _, ha⟩ => ⟨_, hp, ha⟩⟩

lemma can_eBoth_iff : Can (A ∧ₑ B) ↔ Can A ∧ Can B := by
  refine ⟨fun ⟨_, ha, hb⟩ => ⟨⟨_,ha⟩, ⟨_,hb⟩⟩, ?_⟩
  rintro ⟨ha, hb⟩
  eff

lemma can_eSome_iff {t : α → ETask} :
    Can (eSome t) ↔ ∃ i, Can (t i) := by
  exact ⟨fun ⟨_, i, ha⟩ => ⟨i, _, ha⟩, fun ⟨i, _, ha⟩ => ⟨_, i, ha⟩⟩

lemma can_eFind_iff [ERep α] {p : α → Prop} :
    Can (eFind p) ↔ ∃ i, p i ∧ Eff i := by
  simp only [eFind, can_eSome_iff, can_ensureE_iff, Eff]

lemma can_eArrow_iff : Can (A ⟶ₑ B) ↔ (Can A → Can B) := by
  constructor
  · intro h h'
    eff_apply h
    eff
  · intro h
    by_cases ha : Can A
    · have := h ha
      eff_intro _
      eff
    · exact ⟨Part.none, fun _ hx => (ha ⟨_, hx⟩).elim⟩

lemma Can.mp (h : Can (A ⟶ₑ B)) : Can A → Can B := can_eArrow_iff.mp h

lemma Can.left (h : Can (A ∧ₑ B)) : Can A := (can_eBoth_iff.mp h).1

lemma Can.right (h : Can (A ∧ₑ B)) : Can B := (can_eBoth_iff.mp h).2

lemma Can.spec {t : α → ETask} (h : Can (eAll t)) (i : α) : Can (t i) := by
  obtain ⟨_, ha⟩ := h
  exact ⟨_, ha i⟩

lemma Can.input [ERep α] {t : α → ETask} (h : Can (eInput t))
    {i : α} (hi : Eff i) : Can (t i) :=
  (Can.spec h i).mp hi

lemma Can.of_enumerate [ERep α] (h : Can (enumerate α)) (x : α) : Eff x := by
  obtain ⟨_, _, hp, _, hf⟩ := h
  obtain ⟨n, ha⟩ := hp x
  exact ⟨_, hf n (natArg n) (natArg_out n) x ha⟩

lemma Can.of_finData {ι : Type u} [ERep ι] (h : Can (finData ι)) (x : ι) : Eff x := by
  apply Can.of_enumerate _ x
  eff

end AbcDConjecture.Transcendence.Effective
