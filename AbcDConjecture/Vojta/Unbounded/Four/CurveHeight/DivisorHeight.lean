/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Transcendence.Arith.Adelic.Defs
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A curve height

A Weil function for a point divisor is expressed by a local parameter and a rational function with
a single pole. Values at exceptional evaluations (zeros or poles) can be changed by a bounded term.
The global heights are absolute logarithmic.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four
open AbcDConjecture.Transcendence.Arith

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace CurveHeight

/-- A local parameter at the chosen place. -/
def parameter (P : Place k F) : F := Classical.epsilon fun x ↦ P.ord x = 1

/-- A function with its only pole at `P`, when such a function exists. -/
def singlePole (P : Place k F) : F := Classical.epsilon fun x ↦
  P.ord x < 0 ∧ ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord x

/-- Logarithm of the absolute value of a residue at an arithmetic embedding. -/
def ld (x : F) (P : Place k F) (v : Emb k) : ℝ := Real.log (v.abv (P.res x))

/-- Nonnegative local contribution detecting proximity to the point `P` at `Q`. -/
def detector (P Q : Place k F) (v : Emb k) : ℝ :=
  max 0 (min (-ld (parameter P) Q v) (ld (singlePole P) Q v))

/-- Extend the detector additively to divisors. -/
def loc (Q : Place k F) : Divisor k F →+ (Emb k → ℝ) :=
  Finsupp.liftAddHom fun P ↦
    AddMonoidHom.mk' (fun n ↦ n • detector P Q) (fun _ _ ↦ add_smul ..)

end CurveHeight

/-- Additive height on divisors. -/
def divHt [CharZero k] [Algebra.IsAlgebraic ℚ k] (Q : Place k F) : Divisor k F →+ ℝ :=
  (Emb.mean k).toAddMonoidHom.comp (CurveHeight.loc Q)

end AbcDConjecture.Vojta.Unbounded.Four
