/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.DivisorHeight
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Transcendence.Arith.Adelic.Defs
public import Mathlib.Data.Finset.Lattice.Fold
import AbcDConjecture.Transcendence.Arith.AlgHeight.Logs
import AbcDConjecture.Transcendence.Arith.Adelic.Basic

/-!
# Tropical transfer on a fixed curve: expressions

`Tropical D L` relates a local expression `L` in logarithmic absolute values to its slope divisor
`D`, computed by replacing the logarithms with negative orders of vanishing. The expressions allow
addition, subtraction and maxima.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.CurveHeight

open AbcDConjecture.Transcendence.Arith

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Slopes and evaluated function correspond. -/
inductive Tropical : Divisor k F → (Place k F → Emb k → ℝ) → Prop
  | zero : Tropical 0 0
  | of_ne_zero {x : F} : x ≠ 0 → Tropical (-divs x) (ld x)
  | sub {d e L M} : Tropical d L → Tropical e M → Tropical (d - e) (L - M)
  | sup {d e L M} : Tropical d L → Tropical e M → Tropical (d ⊔ e) (L ⊔ M)

namespace Tropical

variable {d e : Divisor k F} {L M : Place k F → Emb k → ℝ}

lemma light [CharZero k] [Algebra.IsAlgebraic ℚ k] (h : Tropical d L) (P : Place k F) :
    Emb.light (L P) := by
  induction h with
  | zero => exact Emb.light_zero
  | of_ne_zero => exact Emb.light_log _
  | sub _ _ ih jh => exact ih.sub jh
  | sup _ _ ih jh => exact ih.max jh

lemma neg (h : Tropical d L) : Tropical (-d) (-L) := by
  simpa only [zero_sub] using zero.sub h

lemma add (h : Tropical d L) (g : Tropical e M) : Tropical (d + e) (L + M) := by
  simpa only [sub_neg_eq_add] using h.sub g.neg

lemma inf (h : Tropical d L) (g : Tropical e M) : Tropical (d ⊓ e) (L ⊓ M) := by
  simpa only [neg_sup, neg_neg] using (h.neg.sup g.neg).neg

lemma nsmul (h : Tropical d L) (n : ℕ) : Tropical (n • d) (n • L) := by
  induction n with
  | zero => simp [Tropical.zero]
  | succ _ ih => simpa only [succ_nsmul] using ih.add h

lemma zsmul (h : Tropical d L) (n : ℤ) : Tropical (n • d) (n • L) := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => simpa only [negSucc_zsmul] using (h.nsmul (n+1)).neg

lemma sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {d : ι → Divisor k F}
    {L : ι → Place k F → Emb k → ℝ} (h : ∀ i, Tropical (d i) (L i)) :
    Tropical (s.sup' hs d) (s.sup' hs L) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h i
  | cons i s hi hne ih => simpa only [Finset.sup'_cons hne] using (h i).sup ih

end Tropical

end AbcDConjecture.Vojta.Unbounded.Four.CurveHeight
