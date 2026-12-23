/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Decoder.PacketStrong
public import AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket.Curves
import AbcDConjecture.ABC.Decoder.Group
import AbcDConjecture.ABC.Decoder.GroupDefs
import AbcDConjecture.ABC.Witt.Vec
import AbcDConjecture.LinearAlgebra.Unitriangular.Basic
import AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket.Transport
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Restricting to elementary lines

Allows applying prior integral box expansion.
-/

public section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket

open Polynomial AbcDConjecture.LinearAlgebra AbcDConjecture.ABC.Decoder AbcDConjecture.ABC.Witt

/-- Strong horizontal packets in particular meet
`ABC.Decoder.PacketSys.Strong` on integral masks. -/
theorem Families.Strong.onInt {d s : ℕ} [NeZero s] {S : Shape d s}
    {P : Families d s} {a : ℝ} {q : ℕ} (h : P.Strong S a q) :
    P.onInt.Strong a q := by
  intro p _
  refine ⟨(h p).dim, (h p).pop, ?_⟩
  intro σ hσ hσ' hq
  obtain ⟨B, hsub, hsize, hw⟩ := (h p).curve σ hσ hσ' hq
  let f := Unitriangular.map (Int.castRingHom (W p s (ZMod p))) (n := d+1)
  refine ⟨fun g => B (f g), fun g => hsub _, fun g => hsize _, fun g i t b => ?_⟩
  obtain ⟨w, wd, we, ws⟩ := hw _ _ ((horizontal_simple S i).left (f g)) (t : W p s (ZMod p)) b
  have eval_line (x : ℤ) :
      Unitriangular.map (evalRingHom (x : W p s (ZMod p)))
          (Unitriangular.map C (f g) * simple i X) = f (g * simple i x) := by
    simp [eval_C_matrix, f]
  exact ⟨w, by simpa only [one_mul] using! wd,
    by simpa only [map_intCast, eval_line] using! we,
    fun x h' hh => by simpa only [map_intCast, eval_line] using! ws x h' hh⟩

end AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket
