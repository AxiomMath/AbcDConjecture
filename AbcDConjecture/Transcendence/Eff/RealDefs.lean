/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Eff.ExternalDefs
public import AbcDConjecture.Transcendence.Eff.AlgDefs
public import AbcDConjecture.Transcendence.Eff.MoreData

/-! # Exact and approximate real tasks -/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Effective

/-- Give as a real algebraic number. -/
def exactR (x : ℝ) : ETask :=
  FIND z : AlgCode, (decodeAlg z : ℝ) = x

/-- Give as a complex algebraic number. -/
def exactC (x : ℂ) : ETask :=
  FIND z : ComplexCode, (decodeComplex z : ℂ) = x

/-! Exact representation for subfields (transcendental elements, if any,
will have no names). In particular for qbar. -/

instance repRealAlg (K : IntermediateField ℚ ℝ) : ERep K := ⟨fun x => exactR x⟩

instance repComplexAlg (K : IntermediateField ℚ ℂ) : ERep K := ⟨fun x => exactC x⟩

example : ERep qbar := inferInstance

end AbcDConjecture.Transcendence.Effective
