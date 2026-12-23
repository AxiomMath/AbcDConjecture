/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Decoder.Spec
import AbcDConjecture.ABC.Decoder.OrbitProof
import AbcDConjecture.ABC.Decoder.PacketRealize
import AbcDConjecture.ABC.Decoder.Robust

/-!
# Existence of packet systems with robust decoding
-/

namespace AbcDConjecture.ABC.Decoder

/-- Strong packet systems with robust decoding exist for all sufficiently large `q`. -/
public theorem decoder : Spec :=
  spec_of_orbit_frame orbitStatement frame_realize

end AbcDConjecture.ABC.Decoder
