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
public import AbcDConjecture.ABC.Cost.FocusSpec
public import AbcDConjecture.ABC.Cost.Scene
public import AbcDConjecture.ABC.Cost.Stack
public import AbcDConjecture.ABC.Cost.Tail
public import AbcDConjecture.ABC.Cost.UpperDefs
public import AbcDConjecture.ABC.Scale
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# One-sided price bounds for decoding errors

The test postcomposes the decoder's column output with the distinguished probe. In the ideal match
it restores the tested stack tensored with the packet wire. The benchmark includes the logarithm of
the probe row dimension.
-/

@[expose] public section

namespace AbcDConjecture.ABC.Cost

/-- One test with cheap errors. -/
def TestSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ},
    R.HasMid w n → 2 ≤ w →
    Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n →
    ∀ i : Fin σ.N,
    HasTest R σ.scene.A σ.scene.T (Fin σ.n → r.B) (Fin σ.n → r.V) d.layout
      (r.red ∘ d.U i.val) (r.red ∘ d.C i)
      (d.P + dist σ.scene.A σ.scene.T * Real.log (Nat.card (Fin σ.n → r.B)) -
        σ.n * σ.S ^ 180)

end AbcDConjecture.ABC.Cost
