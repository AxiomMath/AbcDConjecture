/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.MatrixApprox.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The common kernel requirement

The discrepancy splits into a common low-rank component and a smaller, label-dependent component.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.ABC.Cost

open AbcDConjecture.Transcendence.MatrixApprox (LowRank)

variable {I X Y F : Type} {n : ℕ}

/-- Stack the rows of the matrices in a family with a shared input space. -/
def vcat (A : I → Matrix Y X F) : Matrix (I × Y) X F :=
  Matrix.of fun p x => A p.1 p.2 x

/-- For each channel, the discrepancy splits into a common part with low rank after stacking
all labels, and a second part with a stronger rank bound at each label. -/
def HasSplit [Field F] [Fintype X] (lam κ B : ℝ) (Δ : I → Fin n → Matrix Y X F) : Prop :=
  ∀ j, ∃ E E' : I → Matrix Y X F,
    (∀ i, Δ i j = E i + E' i) ∧
    LowRank (Real.exp (-lam * B) * Fintype.card X) (vcat E) ∧
    ∀ i, LowRank (Real.exp (-κ * B) * Fintype.card X) (E' i)

end AbcDConjecture.ABC.Cost
