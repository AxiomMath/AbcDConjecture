/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Transport.ExpansionSpec
import AbcDConjecture.ABC.Transport.BoxMain
import AbcDConjecture.ABC.Transport.ExpansionPath
import AbcDConjecture.ABC.Transport.HermiteMain

/-!
# Box expansion (end of §7)
-/

namespace AbcDConjecture.ABC.Transport.Expansion

public theorem proved : Spec :=
  of_geometry_hermite boxTheorems Hermite.established

end AbcDConjecture.ABC.Transport.Expansion
