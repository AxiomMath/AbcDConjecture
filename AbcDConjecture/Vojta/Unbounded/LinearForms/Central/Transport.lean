/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.LinearForms.Central.CentralShift
import AbcDConjecture.Vojta.Unbounded.LinearForms.Central.Construction
import AbcDConjecture.Vojta.Unbounded.LinearForms.AlgebraicTransport.HermiteBounds

/-! # Transport
-/

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.Central

public theorem shiftBound : ShiftBound :=
  of_hermite AlgebraicTransport.Hermite.interpolationBound

end AbcDConjecture.Vojta.Unbounded.LinearForms.Central
