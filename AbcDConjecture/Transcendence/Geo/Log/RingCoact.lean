/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Deep.Comonad.Algebra
public import AbcDConjecture.Transcendence.Geo.ModSh.Sections

/-! # Multiplicative Godement coactions

The coaction on a family of stalks with multiplicative sheets preserves products and the unit.
For a ring sheaf, combining this with its additive coaction gives a ring homomorphism.
Neither statement requires a pre-log structure.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Transcendence

open Site

variable {X : Site}

namespace Sheets

variable {R : X.pt → Type*} [∀ p, MulOneClass (R p)] (a : Sheets R) [h : a.HasMul]

/-- The multiplicative coaction on the stalk at `p`. -/
def coactMulHom (p : X.pt) : R p →* G R p where
  toFun := a.coact p
  map_one' := h.one.coact p
  map_mul' := h.mul.coact p

end Sheets

/-- The ring homomorphism induced by the coaction on a ring sheaf. -/
def RingSh.coact (A : RingSh X) (p : X.pt) : A p →+* G A p where
  __ := A.sheets.coactAddHom p
  __ := A.sheets.coactMulHom p

end AbcDConjecture.Transcendence
