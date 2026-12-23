/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Eff.RealDefs

/-!
# Presenting a number field

The name for a number field here is a list of generators (as algebraic
numbers, with fixed complex embedding). Elements are represented as usual
via `exactC`.

For coefficients, `coeffData` allows either this name or a flag saying to use
qbar.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Effective

def genField (l : List qbar) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ((Subtype.val : qbar → ℂ) '' {x | x ∈ l})

def coeffField (l : Option (List qbar)) : IntermediateField ℚ ℂ :=
  l.elim qbar genField

def coeffData (K : IntermediateField ℚ ℂ) : ETask :=
  FIND l, K = coeffField l

end AbcDConjecture.Transcendence.Effective
