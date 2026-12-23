/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Topology.Defs.Filter

/-! # Noetherian schemes of finite type
-/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta

/-- The source of a finite-type morphism to a Noetherian scheme is Noetherian. -/
public lemma isNoetherian_of_finiteType {X Y : Scheme} (p : X ⟶ Y)
    [IsLocallyNoetherian Y] [CompactSpace Y] [LocallyOfFiniteType p] [QuasiCompact p] :
    AlgebraicGeometry.IsNoetherian X where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p

end AbcDConjecture.Vojta
