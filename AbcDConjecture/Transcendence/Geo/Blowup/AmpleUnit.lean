/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Ample

/-! # Unit loci of sections of ample line bundles -/

@[expose] public section

open AbcDConjecture _root_.AlgebraicGeometry

namespace AbcDConjecture.AlgebraicGeometry.Scheme

variable {X : Scheme.{0}}

/-- The locus is cut out as the unit locus of a section of an ample line. -/
def AmpleUnit (U : Set X) : Prop :=
  ∃ (L : X.Line) (s : X.Raw), L.IsAmple ∧ L.Reg s ∧ (∀ x, IsUnit (s x) ↔ x ∈ U)

end AbcDConjecture.AlgebraicGeometry.Scheme
