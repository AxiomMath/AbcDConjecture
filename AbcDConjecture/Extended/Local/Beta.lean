/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Extended.Local.Definitions
public import Mathlib.Data.Nat.Prime.Defs
import AbcDConjecture.Extended.Local.Units
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic

/-! # The equality and strictness cases for the W94 exponents of Section 9 -/

namespace AbcDConjecture.Extended

/-- The Wooley exponent in Section 9 reaches the triangular cap exactly at two units. -/
public theorem wooleyExponent_properties {n : ℕ} (hn : 2 ≤ n)
    (x : Fin (n + 1) → ℤ) (hx : IsPrimitiveRelation Finset.univ x) {p : ℕ} (hp : p.Prime) :
    2 ≤ unitCount x p ∧ wooleyExponent x p = n.choose 2 - (unitCount x p - 1).choose 2 ∧
      wooleyExponent x p ≤ n.choose 2 ∧
      (wooleyExponent x p = n.choose 2 ↔ unitCount x p = 2) ∧
      (wooleyExponent x p < n.choose 2 ↔
        (Finset.univ.filter (fun i ↦ p ∣ (x i).natAbs)).card ≤ n - 2) := by
  have hα : 1 < unitCount x p := by
    obtain ⟨i, j, hij, hi, hj⟩ := exists_two_not_dvd x hx hp
    exact Finset.one_lt_card.mpr ⟨i, by simpa using hi, j, by simpa using hj, hij⟩
  have hsum : (Finset.univ.filter (fun i ↦ p ∣ (x i).natAbs)).card + unitCount x p = n + 1 := by
    simpa [unitCount] using Finset.univ.card_filter_add_card_filter_not (fun i ↦ p ∣ (x i).natAbs)
  have hcap := Nat.choose_ne_zero hn
  have hcut := Nat.choose_eq_zero_iff (n := unitCount x p - 1) (k := 2)
  unfold wooleyExponent
  exact ⟨hα, rfl, Nat.sub_le .., by omega, by omega⟩

end AbcDConjecture.Extended
