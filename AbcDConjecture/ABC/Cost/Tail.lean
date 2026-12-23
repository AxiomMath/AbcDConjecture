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
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Fintype.Powerset

/-!
# Stacked error array

A single discrepancy array contains the errors for every label. A local map at `M` can select any
substack, so the same array describes the errors of both tests.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.ABC.Cost

open AbcDConjecture.Transcendence.MatrixApprox (piKronecker)

variable {I D b V A C F : Type} [Field F] {n : ℕ}

/-- The high-discrepancy tail of `piKronecker f`, expanded around `g`. -/
def tail (β : ℝ) (f g : Fin n → Matrix V b F) : Matrix (Fin n → V) (Fin n → b) F :=
  ∑ J : Finset (Fin n) with β * n < J.card, piKronecker (J.piecewise (f - g) g)

/-- Indices of the four sites in order: A (packet input), L (transport column),
M (label and transport row), and T (packet output). -/
abbrev TailIdx (n : ℕ) (I D b V : Type) :=
  (Fin n → b) × (Fin n → D) × (I × (Fin n → D)) × (Fin n → V)

/-- The error array before copying masks, inserting probes, or decoding. Each transport
coefficient multiplies the high-discrepancy tail at the given label and masks. -/
def tailTensor (β : ℝ) (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F) : TailIdx n I D b V → F :=
  fun (a, x, (i, y), v) =>
    (∏ j, R i j (y j) (x j)) *
      tail β (fun j => f (m (x j))) (fun j => g i j (l (y j))) v a

end AbcDConjecture.ABC.Cost
