/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Vojta.Geometry.HeightAndFiniteness

/-! # The bounded-degree height inequality off the geometric exception -/

namespace AbcDConjecture.Vojta

/-- Input C (§10): every positive slope below the geometric threshold gives
the open height bound. -/
public theorem height_bound_on_open : HeightBoundOnOpen :=
  Geometry.openHeightBound

end AbcDConjecture.Vojta
