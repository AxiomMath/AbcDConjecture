/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The two-site test on one tensor factor

The test is a linear transformation given by a wire product at one site and a decoding map at the
other.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.ABC.Cost

variable {X H B V K : Type} [Fintype H] [Fintype V] [CommSemiring K]

/--
Two-site test on one tensor factor. The input has layout `X` and an extra row index `H` at `T`. The
output adds packet indices `B` at `A` and `T`. The wire with index `V` connects the two sites. The
kernel `f` acts locally at `A`, and `g` acts locally at `T`, reading and returning a probe row. All
other indices are unchanged. Postcomposing the decoder with the distinguished probe gives the
required row-index format for `g`.
-/
def act (f : X × H → B → V → K) (g : X × H → B → V → H → K)
    (Z : X × H → K) : (X × H) × B × B → K :=
  fun y => ∑ w, ∑ h, g y.1 y.2.2 w h * (f y.1 y.2.1 w * Z (y.1.1, h))

end AbcDConjecture.ABC.Cost
