/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Obstruction
import AbcDConjecture.ABC.Assembly.Reduction
import AbcDConjecture.ABC.Cost.Main

/-!
# The finite obstruction theorem

Combining assembly (§§5–8) with the tensor price argument (§§9–12).
-/

namespace AbcDConjecture.ABC

public theorem finite_obstruction : FiniteObstruction :=
  Assembly.reduction Cost.no_transport

end AbcDConjecture.ABC
