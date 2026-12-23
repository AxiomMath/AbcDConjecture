/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Eff.Data

/-! Effective data for a finite type. -/

namespace AbcDConjecture.Transcendence.Effective

@[expose] public noncomputable def finData (α : Type*) [ERep α] : ETask := decEqE α ∧ₑ listAll α

end AbcDConjecture.Transcendence.Effective
