/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Vojta.Statements

/-! # Comparison of projective embeddings

A global projective embedding is given by a single finite set of homogeneous coordinates.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.Vojta.Comparison

open AbcDConjecture.AlgebraicGeometry

/-- Identify the projectivity hypothesis of the height and finiteness theorems with the
projective embedding class. -/
public lemma projective_iff {X S : Scheme.{0}} (f : X ⟶ S) : Projective f ↔ IsProjective f := by
  unfold Projective
  rw [show IsProjective f ↔ ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ PSpace ι),
        IsClosedImmersion (prod.lift f g) from ⟨(·.embedding), (⟨·⟩)⟩]
  exact exists_congr fun ι => by rw [PSpace.eq_proj]

end AbcDConjecture.Vojta.Comparison
