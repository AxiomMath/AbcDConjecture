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
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation

/-!
# The four-term first-order curve test

This test uses the affine chart where the first coordinate is one. Its inputs are an
equation `f`, the proposed normalization genus `g` (zero or one), the plane degree `m`,
and the proposed number `r` of marked points on the normalization. Once these inputs are
fixed, the test is first-order in field operations. Its formulas are defined over any
field; the geometric application is over the algebraic closure of the rationals.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.LowGenus

variable {k : Type*} [Field k]

/-- Admissible source type: the line for `g = 0`, or a short Weierstrass equation
with nonzero discriminant expression for `g = 1`. -/
def Source (g : ℕ) (a b : k) : Prop :=
  g = 0 ∨ g = 1 ∧ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0

/-- Point on the source: `0` codes infinity, `![1, x, y]` codes an affine point. -/
def On (g : ℕ) (a b : k) (p : Fin 3 → k) : Prop :=
  p = 0 ∨ p 0 = 1 ∧ (if g = 0 then p 2 = 0 else p 2 ^ 2 = p 1 ^ 3 + a * p 1 + b)

/-- A nonnegative pole order allowed in the source basis; the cubic omits order one. -/
def Valid (g j : ℕ) : Prop := g = 0 ∨ j ≠ 1

/-- Basis monomial of pole order `j` at infinity in the intended model (for valid `j`). -/
def term (g j : ℕ) (x y : k) : k :=
  if g = 0 then x ^ j else if j % 2 = 0 then x ^ (j / 2) else x ^ ((j - 3) / 2) * y

open Classical in
/-- Value of a basis monomial as a section for `m∞` (used for `j ≤ m`). -/
def wt (g m j : ℕ) (p : Fin 3 → k) : k :=
  if Valid g j then (if p 0 = 0 then if j = m then 1 else 0 else term g j (p 1) (p 2)) else 0

/-- Evaluate the section specified by the coefficients `s` at the coded point `p`. -/
def ev (g : ℕ) {m : ℕ} (s : Fin (m + 1) → k) (p : Fin 3 → k) : k :=
  ∑ j, s j * wt g m j p

/-- The four sections sum to zero, have no common zero and are each nonzero somewhere.
Their ratios satisfy `f` on the chart, and precisely `r` points have a zero coordinate. -/
def Conditions (S : (Fin 3 → k) → Prop) (r : ℕ) (f : MvPolynomial (Fin 2) k)
    (v : Fin 4 → (Fin 3 → k) → k) : Prop :=
  (∀ p, S p → (∑ i, v i p) = 0) ∧
  (∀ p, S p → ∃ i, v i p ≠ 0) ∧
  (∀ i, ∃ p, S p ∧ v i p ≠ 0) ∧
  (∀ p, S p → v 0 p ≠ 0 → f.eval ![v 1 p / v 0 p, v 2 p / v 0 p] = 0) ∧
  (∃ mark : Fin r → Fin 3 → k, Function.Injective mark ∧
    ∀ p, (∃ j, mark j = p) ↔ S p ∧ ∃ i, v i p = 0)

/-- The test asks for an admissible source and four sections satisfying `Conditions`. -/
def test (g m r : ℕ) (f : MvPolynomial (Fin 2) k) : Prop :=
  ∃ a b : k, Source g a b ∧ ∃ s : Fin 4 → Fin (m + 1) → k,
    Conditions (On g a b) r f (fun i => ev g (s i))

end AbcDConjecture.Vojta.Unbounded.Four.LowGenus
