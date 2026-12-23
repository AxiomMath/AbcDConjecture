/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul

/-!
# Families of packets

A packet family consists of a common projection and a section for each index.
Concrete packets arise as low-order jets at points of a unipotent homogeneous space.
-/

@[expose] public section

namespace AbcDConjecture.ABC.Decoder

/-- A family of packets in a common ambient space with common projection.
The types `V` and `B` index coordinates of the two spaces. -/
structure Packet (G : Type) (p : ℕ) [Fact p.Prime] where
  V : Type
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  π : Matrix B V (ZMod p)
  F : G → Matrix V B (ZMod p)
  left_inv (g : G) : π * F g = 1

attribute [instance]
  Packet.finV Packet.finB Packet.inhV Packet.inhB Packet.decV Packet.decB

/-- One family of packets per prime. -/
abbrev PacketSys (G : Type) := ∀ (p : ℕ) [Fact p.Prime], Packet G p

end AbcDConjecture.ABC.Decoder
