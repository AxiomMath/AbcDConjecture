/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Remarks.Arithmetic.FourPowerBound
public import AbcDConjecture.Remarks.ClosedExceptionalLocus
import AbcDConjecture.Arithmetic.Abcd
import AbcDConjecture.Vojta.StrongBombieriLang

/-! # The radical and exceptional-locus bounds for the four-power equation -/

namespace AbcDConjecture.Remarks

/-- Three is the sharp four-term radical exponent. -/
public theorem fourTermAbcd : FourTermAbcd := fourTerm_radical_exponent_sharp

/-- Strong Bombieri–Lang finiteness holds with a proper closed exceptional locus. -/
public theorem strongBombieriLangWithClosedExceptionalLocus :
    StrongBombieriLangWithClosedExceptionalLocus := Vojta.strong_bombieri_lang

end AbcDConjecture.Remarks
