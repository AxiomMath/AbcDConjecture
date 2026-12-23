/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Data.Fin.VecNotation
public import AbcDConjecture.Vojta.Unbounded.Four.Necessity.Dyadic

/-!
# Parameters and involutions on genus-zero and genus-one curves

In genus zero, `t` parametrizes the curve with as many of the marks as possible at `0` and
infinity, and `S` consists of the other marks. The distinguished point `O` is `t = 1`,
`x = 1/(t−1)`, and the opposition `j` is the identity.

In genus one `t = 1`, `S` is the full set of marks, `x` is the Weierstrass `x`-coordinate, and `O`
is the point at infinity. The involution `j` negates the `y`-coordinate.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.Necessity

open AbcDConjecture.Transcendence (qbar)

variable {F : Type*} [Field F] [Algebra qbar F]

/-- Functions and points exhibiting the fixed-field excess on a low-genus marked curve. -/
structure Setup (f : Fin 4 → F) (c : ℝ) where
  O : Place qbar F
  t : F
  t_ne : t ≠ 0
  x : F
  poles_x : poles x ≤ Finsupp.single O 2
  S : Finset (Place qbar F)
  origin : S.Nonempty → O ∈ S
  cover : marks qbar f ⊆ marks qbar ![1, t] ∪ S
  cost : c * S.card ≤ deg (lineDiv qbar f)
  j : Place qbar F ≃ Place qbar F
  σ : F ≃ₐ[qbar] F
  σt : σ t = t
  σx : σ x = x
  ord_j (Q) (z) : (j Q).ord z = Q.ord (σ z)
  res_j (Q) (z) : (j Q).res z = Q.res (σ z)
  pair (Q) : ∃ z, divs z = Finsupp.single Q 1 + Finsupp.single (j Q) 1 - Finsupp.single O 2
  P : ℕ → Place qbar F
  a : ℕ
  power (n) : (P n).res t = (a : qbar) ^ ((2 : ℕ) ^ n)
  fast : Fast (fun n ↦ (P n).res x)
  fixed : ∃ (E : IntermediateField ℚ qbar) (_ : FiniteDimensional ℚ E) (T : Set F),
    IntermediateField.adjoin qbar T = ⊤ ∧ ∀ n, ∀ z ∈ T, (P n).res z ∈ E ∧ (j (P n)).res z ∈ E

end AbcDConjecture.Vojta.Unbounded.Four.Necessity
