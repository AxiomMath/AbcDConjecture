/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Topology.KrullDimension
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.KrullDimension
import Mathlib.Topology.Basic
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Sober

/-! # Positive Krull dimension of irreducible spaces
-/

open TopologicalSpace Topology

namespace AbcDConjecture.Vojta

/-- An irreducible sober space has positive Krull dimension exactly when it has distinct points. -/
public lemma nontrivial_iff_topologicalKrullDim_pos (X : Type*) [TopologicalSpace X] [QuasiSober X]
    [T0Space X] [IrreducibleSpace X] :
    Nontrivial X ↔ 0 < topologicalKrullDim X := by
  let : OrderTop (IrreducibleCloseds X) :=
    { top := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
      le_top := fun _ => Set.subset_univ _ }
  rw [topologicalKrullDim, Order.krullDim_pos_iff_of_orderTop]
  let _ := specializationOrder X
  exact (irreducibleSetEquivPoints (α := X)).symm.toEquiv.nontrivial_congr

end AbcDConjecture.Vojta
