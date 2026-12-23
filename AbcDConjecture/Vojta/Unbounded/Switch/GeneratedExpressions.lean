/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Multiset.ZeroCons
public import Mathlib.Logic.Function.Basic

/-!
# Generated chart expressions

The grammar records coordinate moves over a field and their determinant factors.
Generated expressions model logarithmic Jacobians: each step multiplies the
remaining expression by the determinant factor of its move.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Switch

open Polynomial Function

/-- Append a coordinate, with `none` indexing the new coordinate. -/
def extend {I K : Type} (x : I → K) (t : K) : Option I → K :=
  fun z => z.elim t x

variable {I K : Type} [Field K] [CharZero K] [DecidableEq I]

/-- Polynomial functions in the other variables. -/
def others (x : I → K) (i : I) : Subalgebra ℚ K :=
  Algebra.adjoin ℚ (x '' {k | k ≠ i})

/-- A tuple transformation with its output tuple, ordinary determinant factor and level. Level one
allows only reflections among homotheties, and coordinate changes in one or two variables. -/
inductive Move (x : I → K) : (I → K) → K → ℕ → Prop
  | reflect (i : I) (a : ℚ) : Move x (update x i ((2 : K) * a - x i)) (-1) 1
  | invert (i : I) : Move x (update x i (x i)⁻¹) (-1 / x i ^ 2) 1
  | pair (i j : I) (h : i ≠ j) :
    Move x (update (update x i (x i)⁻¹) j (x j / x i)) (-1 / x i ^ 3) 1
  | monic (i : I) (p : K[X]) (hm : p.Monic) (hd : 2 ≤ p.natDegree)
      (hc : ∀ n, p.coeff n ∈ others x i) :
    Move x (update x i (p.eval (x i))) ((derivative p).eval (x i)) p.natDegree

variable [Fintype I]

/-- Separated expressions are products of translated coordinates. -/
def Separated (x : I → K) (j : K) : Prop :=
  ∃ c : I → ℚ, j = ∏ i, (x i - c i)⁻¹

/-- A generated expression of specified costs. Each occurrence of a transformation
contributes its level to the multiset. -/
inductive Generated : (I → K) → K → Multiset ℕ → Prop
  | sep {x : I → K} {j : K} (h : Separated x j) : Generated x j 0
  | step {x y : I → K} {d j : K} {n : ℕ} {l : Multiset ℕ}
      (move : Move x y d n) (tail : Generated y j l) : Generated x (d * j) (n ::ₘ l)

end AbcDConjecture.Vojta.Unbounded.Switch
