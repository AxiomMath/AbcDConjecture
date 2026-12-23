/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Assembly.Plan
public import AbcDConjecture.ABC.Assembly.Setup
public import AbcDConjecture.ABC.Decoder.GroupDefs
public import AbcDConjecture.ABC.Decoder.Packet
public import AbcDConjecture.ABC.Decoder.PacketStrong
public import AbcDConjecture.ABC.Scale
public import AbcDConjecture.ABC.Seed
public import AbcDConjecture.ABC.Transport.BoxSpec
public import AbcDConjecture.ABC.Transport.Core
public import AbcDConjecture.ABC.Transport.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs

/-!
# Two-stage networks of packet transport matrices

The common transport matrix `P₀` goes to the hub, and each `Qᵢⱼ` goes from the hub to a mask list
indexed by a label and channel. Both stages have bounds on height and on discrepancy rank.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.ABC.Assembly

open Decoder Transport Real

variable {σ : Scale} {seed : Seed σ}

/-- Two-stage network. Use `Good` to speak about all sufficiently
large primes at once. -/
structure Network (r : Plan seed) (q : ℕ) (P : PacketSys (G seed.s ℤ)) where
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  [nonempty : Nonempty D]
  minus : D → Box seed.s r.start
  plus : D → Box seed.s r.hub
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  via : Matrix D D ℤ
  leg : Fin σ.N → Fin σ.n → Matrix D D ℤ
  via_good : Good P (fun x => (minus x).val) (fun x => (plus x).val) via
    (q * r.hub * exp r.start) (exp (-σ.lam * σ.B))
  leg_good : ∀ i j,
    let c := q * r.far i * exp r.hub
    Good P (fun x => (plus x).val) (fun x => (plus x).val * central seed.s (r.y i j))
      (leg i j) (c + 0 + c) (exp (-σ.kappa * σ.B))

attribute [instance] Network.fin Network.dec Network.nonempty

open Filter

/-- Networks of polynomial size exist for sufficiently large `q`, for
any system of strong packets. -/
def NetworksExist : Prop :=
  ∀ {σ : Scale} {seed : Seed σ} (r : Plan seed),
    ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G seed.s ℤ),
      P.Strong σ.a q → ∃ n : Network r q P, Fintype.card n.D ≤ q ^ e

end AbcDConjecture.ABC.Assembly
