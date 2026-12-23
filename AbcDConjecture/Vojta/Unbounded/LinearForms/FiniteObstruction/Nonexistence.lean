/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.LinearForms.FiniteObstruction.Lists
import AbcDConjecture.Vojta.Unbounded.LinearForms.Encoding.Existence
import AbcDConjecture.Vojta.Unbounded.LinearForms.Central.Transport
import AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket.Existence
import AbcDConjecture.Vojta.Unbounded.LinearForms.TransportPrice.Obstruction
import AbcDConjecture.Vojta.Unbounded.LinearForms.FiniteObstruction.Exclusion

/-! # Nonexistence
-/

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.FiniteObstruction

public theorem listObstruction : ListObstruction :=
  combine Encoding.constantJetBound Central.shiftBound
    HorizontalPacket.robustPacketExistence TransportPrice.noTransport

end AbcDConjecture.Vojta.Unbounded.LinearForms.FiniteObstruction
