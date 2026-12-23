/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Assembly.Spec
public import AbcDConjecture.ABC.Cost.Data
public import AbcDConjecture.ABC.Obstruction
import AbcDConjecture.ABC.Assembly.Assemble
import AbcDConjecture.ABC.Assembly.NetworkProof
import AbcDConjecture.ABC.Decoder.Main
import AbcDConjecture.ABC.Polar
import AbcDConjecture.ABC.Polar.Signs
import AbcDConjecture.ABC.Transport.BoxMain
import AbcDConjecture.ABC.Transport.ExpansionMain

/-!
# Reduction to the incompatibility of transport and saving

`assembly` gives transport data from probes with polynomial certificates. `reduction` deduces the
finite obstruction from the incompatibility of transport and saving.
-/

public section

namespace AbcDConjecture.ABC.Assembly

open Transport

theorem assembly : Spec :=
  assemble Polar.signs Polar.polar Decoder.decoder boxTheorems
    (networksExist boxTheorems Expansion.proved)

/-- Reduce the finite obstruction to price-theoretic incompatibility. -/
theorem reduction : Cost.NoTransport → FiniteObstruction :=
  obstruct assembly

end AbcDConjecture.ABC.Assembly
