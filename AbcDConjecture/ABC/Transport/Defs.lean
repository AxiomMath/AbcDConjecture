/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Decoder.Packet
public import AbcDConjecture.ABC.Transport.Core
public import AbcDConjecture.Transcendence.MatrixApprox.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Transports of mask lists

A `Trip` asserts the existence of an integral transport matrix between two mask lists, with a
logarithmic row-sum bound and a relative-rank bound on the discrepancy. The bounds hold
simultaneously at all sufficiently large primes, even after simultaneous left translation of both
lists.

A `Ride` consists of trips in both directions between two fixed lists. A `Shuttle` allows any lists
with the prescribed empirical laws on a common index set of suitable divisible cardinality.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.ABC.Transport

open Decoder AbcDConjecture.Transcendence.MatrixApprox Filter

variable {G ι κ : Type} [Mul G] [Fintype ι] [Fintype κ]

/-- Transport estimates at a single prime (relative-rank bound). -/
def Leaks {p : ℕ} [Fact p.Prime] (P : Packet G p) (x y : ι → G)
    (R : Matrix ι ι ℤ) (ℓ : ℝ) : Prop :=
  LowRank (ℓ * Fintype.card ι * Fintype.card P.B)
    (discrepancy (P.F ∘ x) (P.F ∘ y) (red p R))

/-- Transport estimates between fixed lists. -/
structure Good (P : PacketSys G) (x y : ι → G)
    (R : Matrix ι ι ℤ) (h ℓ : ℝ) : Prop where
  det_ne [DecidableEq ι] : R.det ≠ 0
  row : RowCost R h
  leaks : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : G), Leaks (P p) (g * x ·) (g * y ·) R ℓ

/-- Existence of a transport between two fixed lists. -/
def Trip (P : PacketSys G) (x y : ι → G) (h ℓ : ℝ) : Prop :=
  ∃ R, Good P x y R h ℓ

/-- Existence of transports in both directions between two fixed lists. -/
structure Ride (P : PacketSys G) (x y : ι → G) (h ℓ : ℝ) : Prop where
  forward : Trip P x y h ℓ
  backward : Trip P y x h ℓ

/-- Existence of transports between expanded lists of any length divisible by `D`. -/
structure Shuttle (P : PacketSys G) (x : ι → G) (y : κ → G) (h ℓ : ℝ) (D : ℕ) : Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      Ride P (x ∘ f) (y ∘ g) h ℓ

end AbcDConjecture.ABC.Transport
