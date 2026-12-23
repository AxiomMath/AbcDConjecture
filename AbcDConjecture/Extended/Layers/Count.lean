/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Transcendence.Arith.Adelic.Defs
public import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.DivisorHeight

/-! # Truncated layer counts for inequality (8) -/

namespace AbcDConjecture.Extended

open Transcendence (qbar)
open Transcendence.Arith
open Vojta.Unbounded.Four Vojta.Unbounded.Four.CurveHeight

/-- The count for one layer in the sum leading to inequality (8): the absolute mean of the
detector height truncated to one rational prime step (and zero at the infinite place). -/
@[expose] public noncomputable def layerCount
    {F : Type} [Field F] [Algebra qbar F] (S : Finset (Place qbar F)) (Q : Place qbar F) : ℝ :=
  Emb.mean qbar fun v ↦ min (v.base.elim 0 (fun p ↦ Real.log p.val))
    (∑ R ∈ S, detector R Q v)

end AbcDConjecture.Extended
