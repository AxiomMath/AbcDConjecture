/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Certificate
public import AbcDConjecture.ABC.Decoder.Decode
public import AbcDConjecture.ABC.Decoder.GroupDefs
public import AbcDConjecture.ABC.Decoder.Packet
public import AbcDConjecture.ABC.Polar.Statement
public import AbcDConjecture.ABC.Witt.Vec
public import AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket.Transport
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Robust horizontal packets

A reduced packet is robust if polarization and certificates of sufficient radius give
robust decoding. `RobustPacketExistence` asks for such packets with horizontal interpolation
at every prime, for all sufficiently large values of the scale parameter.
-/

@[expose] public section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket

open AbcDConjecture.ABC AbcDConjecture.ABC.Witt AbcDConjecture.ABC.Polar
  AbcDConjecture.ABC.Decoder Filter

/-- Given polarization and sufficient jet radius, a packet robustly
decodes probes with certificates. -/
def Robust {d s p : ℕ} [NeZero d] [Fact p.Prime]
    (P : Packet (Reduct d s p) p) (a : ℝ) (q : ℕ) : Prop :=
  ∀ {n : ℕ} {σ L Alt Row Col : Type}
    [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ}
    {z : L → σ → W p s (ZMod p)} {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
    {D degree radius β : ℝ},
    Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)) →
    (∀ target, HasCert z S first target degree radius) →
    0 ≤ D → degree ≤ D → 0 ≤ β →
    (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius →
    HasDecode β S first P.π
      (fun i j mask => P.F (mask * central d (∑ x, (A j x : W p s (ZMod p)) * z i x)))

/-- For any block shape and aperture, packet systems with robust decoding
and horizontal interpolation exist for all sufficiently large `q`. -/
def RobustPacketExistence : Prop :=
  ∀ {d s : ℕ} [NeZero d] [NeZero s] (S : Shape d s), 2 ≤ s →
    ∀ (a : ℝ), 0 < a → a ≤ 1/4 →
      ∀ᶠ q : ℕ in atTop, ∃ P : Families d s,
        P.Strong S a q ∧ ∀ (p : ℕ) [Fact p.Prime], Robust (P p) a q

end AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket
