/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Galois
public import AbcDConjecture.Transcendence.Eff.NumberFieldDefs
public import AbcDConjecture.Transcendence.Eff.Tactic

/-!
# Effective arithmetic and Galois action over `qbar`
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Effective

/-- qbar is an effective field. -/
class EnumQbar : Prop where
  can : Can (enumField qbar)
attribute [effect] EnumQbar.can

/-- Tuple orbit algorithm (absolute Galois action). -/
class GQOrbit : Prop extends EnumQbar where
  orbit : Can (INPUT l : List qbar, FIND s : Finset (List qbar),
    ∀ t, t ∈ s ↔ ∃ σ : GQ, l.map σ = t)

end AbcDConjecture.Transcendence.Effective
