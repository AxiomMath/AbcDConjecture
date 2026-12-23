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
public import AbcDConjecture.ABC.Transport.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hermite moves on a simple-root line

The mask lists are consecutive integer nodes with a uniform multiplicity. Translating the nodes by
an arbitrary integer offset admits transports in both directions with small leakage and controlled
cost. Each transport matrix is integral, and the two matrices need not be inverses.
-/

@[expose] public section

namespace AbcDConjecture.ABC.Transport.Hermite
open Decoder Filter

/-- At a fixed aperture budget `σ`, for large enough `q` and any strong packet system,
we can transport between the indicated lists in both directions.
Here `m` is node count and `ν` is repetition count. -/
def Spec : Prop :=
  ∀ {s : ℕ} {a σ : ℝ}, 2 ≤ s → 0 < a → a ≤ 1 / 4 →
    0 < σ → σ ≤ a / (2 * (s : ℝ) ^ 3) →
    ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
      ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
        (m : ℝ) ≤ 12 * (s : ℝ) ^ 2 / σ ^ 2 ∧ (ν : ℝ) ≤ σ * q ∧
        ∀ (i : Fin s) (g : G s ℤ) (t : ℤ),
          Ride P (fun j : Fin m × Fin ν => g * simple i (j.1.val : ℤ))
            (fun j => g * simple i (t + j.1.val))
            (10 * m * ν * Real.log (2 + m + |(t : ℝ)|))
            (10 * (s : ℝ) ^ 3 * σ / a)

end AbcDConjecture.ABC.Transport.Hermite
