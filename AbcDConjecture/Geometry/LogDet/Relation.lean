/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Constant relations among a finite family -/

@[expose] public section

namespace AbcDConjecture.LogDet

/-- The kernel of the linear combination map on the coefficient space. -/
def relations (k : Type*) {J M : Type*} [Field k] [Fintype J]
    [AddCommGroup M] [Module k M] (x : J → M) : Submodule k (J → k) :=
  (Fintype.linearCombination k x).ker

end AbcDConjecture.LogDet
