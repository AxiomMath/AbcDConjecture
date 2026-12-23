/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.Algorithm.Computability
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus

/-!
# Computability and minimality of the four-term exceptional locus
-/

namespace AbcDConjecture.Vojta.Unbounded

open AbcDConjecture.Transcendence (qbar)
open Four

/-- The smallest exceptional locus exists at each real `c > 1`, and equations of the exceptional
curves and their union can be computed for rational `c > 1`. -/
@[expose] public def MinimalFourTermException : Prop :=
  (∀ c : ℝ, 1 < c → Smallest c) ∧ CanCompute (AlgEquiv.refl : qbar ≃ₐ[ℚ] qbar) bad

end AbcDConjecture.Vojta.Unbounded
