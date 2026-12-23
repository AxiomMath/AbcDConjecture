/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Arithmetic jet programs

A tape is a sequence of sandwiches over a ring. Each sandwich applies a power series matrix
at the cusp and then shortens the result through a chain of centers. We represent a finite
jet by the global coefficients of its polynomial representative, so shortening takes the
remainder modulo `(X - x)^m`. Matrices act on columns. With memory, the order is
jet-state-memory, and `layout` rebrackets this order for a sensor.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.MumfordTate.L

open scoped Kronecker

/-! ## Sequences of matrices -/

variable {K L X Y : Type}

/-- Execution of the first `s` steps of a matrix sequence, with index types `V i` at
interface number `i`. -/
def msteps [Semiring K] {V : ℕ → Type} [∀ i, Fintype (V i)] [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i + 1)) (V i) K) : ∀ s : ℕ, Matrix (V s) (V 0) K
  | 0 => 1
  | i + 1 => A i * msteps A i

/-! ## Polynomial operations -/

/-- Re-expand `q` coefficients at the old center into the first `p` coefficients at the
new center, displaced by `x`. -/
def shiftMatrix [Semiring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  Matrix.of fun i j => (j.val.choose i.val : K) * x ^ (j.val - i.val)

/-- Shorten by taking remainder modulo `(X - x)^p`. -/
def trim [Ring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  shiftMatrix p p (-x) * shiftMatrix p q x

/-! ## The tape -/

/-- Sequence of chains of centers. Index `j = 0` is at the output end of a chain (whose
length `size` omits); index `j = depth - 1` is at the cusp. -/
structure Tape (K : Type) where
  depth : ℕ
  size : ℕ → ℕ
  center : ℕ → ℕ → K

namespace Tape

variable (t : Tape K)

/-- Map all centers. -/
def map (f : K → L) : Tape L :=
  ⟨t.depth, t.size, fun i j => f (t.center i j)⟩

/-- Length at a station or internal step. It is unchanged by `map`. -/
abbrev len (m j : ℕ) : ℕ :=
  Nat.casesOn j m (fun e => t.size e * m)

@[simp] theorem len_zero (m : ℕ) : t.len m 0 = m := rfl

variable [Ring K]

end Tape

/-! ## Memory layout -/

/-- Rebracket the jet-state-memory indices for a sensor. -/
def layout {I J P Q : Type} (A : Matrix (I × X × P) (J × Y × Q) K) :
    Matrix ((I × X) × P) ((J × Y) × Q) K :=
  A.submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)

variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

/-! ## Functoriality -/

variable [Ring K] [Ring L] (f : K →+* L)

end AbcDConjecture.Transcendence.MumfordTate.L
