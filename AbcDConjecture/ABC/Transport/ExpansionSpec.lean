/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Decoder.PacketStrong
public import AbcDConjecture.ABC.Transport.BoxSpec
public import AbcDConjecture.ABC.Transport.Defs
public import Mathlib.Analysis.Complex.Exponential

/-!
# Uniform height and leakage bounds for box expansion
-/

@[expose] public section

namespace AbcDConjecture.ABC.Transport.Expansion

open Decoder Filter

/--
Transport between boxes at log scales `L` and `L'` separated by `j` steps of the geometric grid.
Once the parameters through `L'` are fixed, the length is bounded by a power of `q`.
-/
def Spec : Prop :=
  ∀ {s : ℕ} {a R L : ℝ}, 10 ^ 6 ≤ s → 0 < a → a ≤ 1 / 4 →
    (s : ℝ) ≤ R → 1 / a ≤ R → R ^ 8 ≤ L →
    ∀ (j : ℕ) {L' : ℝ}, L' = (1 + 1 / (8 * (s : ℝ))) ^ j * L →
      ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
        ∃ D : ℕ, D ≤ q ^ e ∧
          Shuttle P (fun g : Box s L => g.val) (fun g : Box s L' => g.val)
            ((q : ℝ) * L' * Real.exp L) (Real.exp (-L / (64 * (s : ℝ)))) D

end AbcDConjecture.ABC.Transport.Expansion
