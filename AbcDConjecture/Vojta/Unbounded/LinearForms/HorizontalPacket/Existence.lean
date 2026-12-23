/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket.Robustness
import AbcDConjecture.ABC.Decoder.Packet
import AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket.Decoding
import AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket.PolynomialTranslates
import AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket.Realization
import AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket.Transport
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.NormNum.Basic

/-!
# Horizontal packets for unbounded-degree finite obstruction

Putting together orbit, interpolation and decoding.
-/

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket

open Filter

/-- Strong packet families with robust decoding. -/
public theorem robustPacketExistence : RobustPacketExistence := by
  intro d s _ _ B _ a ha ha'
  filter_upwards [eventually_ge_atTop (d^3)] with q hq
  have h (p : ℕ) [Fact p.Prime] :
      ∃ P : AbcDConjecture.ABC.Decoder.Packet (Reduct d s p) p,
        Supports B P a q ∧ Robust P a q := by
    obtain ⟨o⟩ := NormalForm.nonempty_orbit p B
    obtain ⟨fr, hfr⟩ := frame_realize o q a hq ha ha'
    exact ⟨_, hfr, fr.robust ha.le (ha'.trans (by norm_num))⟩
  exact ⟨fun p _ => (h p).choose, fun p _ => (h p).choose_spec.1, fun p _ => (h p).choose_spec.2⟩

end AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket
