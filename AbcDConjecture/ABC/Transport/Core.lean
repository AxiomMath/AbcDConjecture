/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Discrepancy, row cost, and matching for integral transports

* `discrepancy x y R`: defect of a transport matrix, expressed in packet coordinates.
* `red`: reduction of an integer matrix modulo a prime.
* `RowCost`: logarithmic row-sum bound at the infinite place.
* `Match` and `EvenFibers`: matching and uniformity of the indices of mask lists.

Transport matrices have integer entries and nonzero determinant, so only the archimedean term of
the height can be nonzero. Transport in the opposite direction need not use the inverse matrix.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.ABC.Transport

variable {ι κ τ G V B K : Type}

/-- Transport discrepancy as in §7.1 (entry-wise form). `x j` and `y i` are packet
sections on input mask `j` and output mask `i`, respectively. -/
def discrepancy [Ring K] (x y : ι → Matrix V B K) (R : Matrix ι ι K) :
    Matrix (ι × V) (ι × B) K :=
  Matrix.of fun (i, v) (j, b) => R i j * (x j v b - y i v b)

/-- Reduction of an integer matrix modulo `p`. -/
def red (p : ℕ) (R : Matrix ι κ ℤ) : Matrix ι κ (ZMod p) :=
  R.map (Int.castRingHom (ZMod p))

/-- Log-scale bound on archimedean absolute row sums. -/
def RowCost [Fintype κ] (R : Matrix ι κ ℤ) (h : ℝ) : Prop :=
  ∀ i, ∑ j, |(R i j : ℝ)| ≤ Real.exp h

/-- The lists agree up to permutation outside a small exceptional set. -/
def Match [Fintype ι] (x y : ι → G) (ℓ : ℝ) : Prop :=
  ∃ e : Equiv.Perm ι, (Nat.card {i // x i ≠ y (e i)} : ℝ) ≤ ℓ * Fintype.card ι

/-- Equal-sized fibers over all elements of the codomain. -/
def EvenFibers (f : κ → ι) : Prop :=
  ∀ a b, Nat.card {j // f j = a} = Nat.card {j // f j = b}

end AbcDConjecture.ABC.Transport
