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
public import AbcDConjecture.ABC.Decoder.PacketStrong
public import AbcDConjecture.ABC.Polar.Statement
public import AbcDConjecture.ABC.Witt.Vec

/-!
# Packet interpolation and robust decoding

For fixed aperture and Witt length, large `q` admits a strong packet system with size bounds and
interpolation on elementary lines. Given probe matrices, certificates, polarization, and suitable
degree and jet-order bounds, the packets admit robust decoding.
-/

@[expose] public section

namespace AbcDConjecture.ABC.Decoder

open AbcDConjecture.ABC.Witt Polar

/-- A packet decodes probe matrices admitting polarization of a Witt jet
certificate. The inequality on `radius` ensures enough jet order even
with a small fraction of arbitrary inputs. -/
def Packet.Robust {s p : ℕ} [NeZero s] [Fact p.Prime]
    (P : Packet (G s ℤ) p) (a : ℝ) (q : ℕ) : Prop :=
  ∀ {n : ℕ} {σ L Alt Row Col : Type}
    [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ}
    {z : L → σ → ℤ} {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
    {D degree radius β : ℝ},
    Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s - 1)) →
    (∀ target, HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius) →
    0 ≤ D → degree ≤ D → 0 ≤ β →
    (a + β * (4 * (s : ℝ) ^ 2)) * n * q * (p : ℝ) ^ (s - 1) ≤ radius →
    HasDecode β S first P.π
      (fun i j mask => P.F (mask * central s (∑ x, A j x * z i x)))

/-- Strong packet systems with robust decoding exist for `q ≥ s³`. -/
def Spec : Prop :=
  ∀ (s : ℕ) [NeZero s], 2 ≤ s →
    ∀ (a : ℝ), 0 < a → a ≤ 1/4 →
      ∀ q : ℕ, s ^ 3 ≤ q → ∃ P : PacketSys (G s ℤ),
        P.Strong a q ∧ ∀ (p : ℕ) [Fact p.Prime], (P p).Robust a q

end AbcDConjecture.ABC.Decoder
