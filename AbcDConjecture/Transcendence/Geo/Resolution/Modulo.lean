/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Resolution.Filtration
public import AbcDConjecture.Transcendence.Geo.Resolution.IdealCongruence

/-!
# Calculation modulo an ideal

Congruence of ideals after adding another (`Same`), and Cartier ideals on a subspace (`Cuts`), as
used in the arithmetic of controlled transforms and monomial factors.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

namespace Same

variable {P : Place k} {H I J C : Ideal P.A} {n : ℕ}

lemma grade (e : Same H I J) (g : Grade H C n I) : Grade H C n J :=
  ⟨e.fil_iff.mp g.le, mt e.fil_iff.mpr g.not_le⟩

end Same

lemma Clean.cuts {P : Place k} {H E : Ideal P.A} {c : ℕ}
    (h : Clean H c) (he : Clean E 1) (hs : Clean (H ⊔ E) (c + 1)) :
    Cuts H E := by
  refine Cuts.of_prime he.exists_generator h.neat.isPrime fun ne le => ?_
  rw [sup_eq_left.mpr le] at hs
  exact Nat.succ_ne_self _ (hs.codim_unique h ne)

lemma Clean.cuts_bot {P : Place k} {E : Ideal P.A} (he : Clean E 1) :
    Cuts ⊥ E :=
  clean_bot.cuts he (by rw [bot_sup_eq]; exact he)

end AbcDConjecture.Transcendence.Resolution
