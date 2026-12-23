/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Extended.Weights
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places

/-! # Weight-threshold layers for inequality (8) -/

namespace AbcDConjecture.Extended

open Vojta.Unbounded.Four

open Classical in
/-- The layer `S_j` used to derive inequality (8): places of the normalized curve whose
geometric coordinate weight exceeds `j`. -/
@[expose] public noncomputable def orderLayer
    {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ} (x : Fin (n + 1) → F) (j : ℕ) :
    Finset (Place k F) :=
  (Finset.univ.biUnion (fun i ↦ (divs (k := k) (x i)).support)).filter
    fun R ↦ j < weight (fun i ↦ R.ord (x i))

end AbcDConjecture.Extended
