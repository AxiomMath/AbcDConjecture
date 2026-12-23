/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.ModSh.Exterior
public import AbcDConjecture.Transcendence.Geo.ModSh.VB
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme

/-!
# Determinant of a framed vector bundle
-/

@[expose] public section

open AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry.Scheme (Line 𝒪)

namespace AbcDConjecture.Transcendence.ModSh

/-- The line representing the top exterior power for a vector bundle of constant rank.
No property is asserted for module sheaves that do not have constant rank. -/
noncomputable def detLine {X : Scheme.{0}} (M : ModSh (𝒪 X)) : Line X :=
  Classical.epsilon fun L => ∀ n, M.VBOfRank n → Nonempty ((M.exterior n).Equiv L.toMod)

end AbcDConjecture.Transcendence.ModSh
