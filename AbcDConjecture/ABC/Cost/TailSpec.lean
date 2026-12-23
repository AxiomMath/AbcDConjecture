/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Cost.Data
public import AbcDConjecture.ABC.Cost.Scene
public import AbcDConjecture.ABC.Cost.Stack
public import AbcDConjecture.ABC.Cost.Tail
public import AbcDConjecture.ABC.Cost.UpperDefs
public import AbcDConjecture.ABC.Scale
public import AbcDConjecture.ABC.Transport.Core
public import AbcDConjecture.Transcendence.Tensor.Layout
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Price of the stacked tail

This is the saving in §12.1 after moving the packet legs but before copying masks,
sending probe rows, and decoding at the final site.
-/

@[expose] public section

namespace AbcDConjecture.ABC.Cost

open AbcDConjecture.Transcendence.Tensor
open Fintype (card)
open Real (log)

/-- The price bound for the high-discrepancy terms in the four-site layout. -/
def TailSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ},
    R.HasMid w n → 2 ≤ w →
    Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n →
    R.Cheap
      ((Layout.atom σ.scene.A _).prod
        ((Layout.atom σ.scene.L _).prod
          ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _))))
      (tailTensor σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
        r.Fminus r.Fplus)
      (dist σ.scene.L σ.scene.M * log (card d.DN) +
        dist σ.scene.A σ.scene.T * log (card (Fin σ.n → r.B)) - σ.n * σ.S ^ 180)

end AbcDConjecture.ABC.Cost
