/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finsupp.Weight

/-!
# Long jets: concentration and dimension estimates

For a family of transformations of positive-slot polynomials, a nonzero simultaneous image has
typical monomials and low-cost coefficients in every chart.

* On an energy simplex of weights `(2j-1)p^j`, row weights concentrate about `D`; high moments also
  control the energy slack.
* Slow dimension growth of coefficient spaces of bounded cost gives large finite-dimensional spaces
  nearly invariant under elementary transformations. Typical monomials have low cost per output
  coefficient, and the high moment controls the tail.
-/

@[expose] public section
noncomputable section
namespace AbcDConjecture.Vojta.Geometry.Jacobian.Count

open MvPolynomial

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]

/-- Polynomial expressions of total degree `≤ t` in elements of `S`. -/
def cost (S : Finset R) (t : ℝ) : Submodule k R :=
  if 0 ≤ t then (Submodule.span k (insert 1 (S : Set R))) ^ ⌊t⌋₊ else ⊥

/-- Exponents: row `i` and slot `j = j'+1` with `j' : Fin m`. -/
abbrev Exps (I : Type) (m : ℕ) := I × Fin m →₀ ℕ

variable {I : Type} {m : ℕ}

open Classical in
def rowWt (p : ℕ) (i : I) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => if s.1 = i then (p : ℝ) ^ (s.2.val + 1) else 0

/-- Shifted energy. -/
def shiftEn (p : ℕ) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => (2 * (s.2.val : ℝ) + 1) * (p : ℝ) ^ (s.2.val + 1)

variable [Fintype I]

/-- Total deviation of row weights. -/
def dev (p : ℕ) (D : ℝ) (e : Exps I m) : ℝ :=
  ∑ i : I, |rowWt p i e - D|

/-- Elementary transformation (e.g. coordinate change, with an appropriate
twist already applied). -/
structure Move (S : Finset R) (p : ℕ) (D H : ℝ)
    (t : Module.End R (MvPolynomial (I × Fin m) R)) : Prop where
  inj : Function.Injective t
  energy (e f : Exps I m) (hf : f ∈ (t (monomial e 1)).support) :
    shiftEn p f ≤ shiftEn p e
  coeff_mem (e f : Exps I m) :
    (t (monomial e 1)).coeff f ∈ cost k S
      (H * (dev p D e + dev p D f + (shiftEn p e - shiftEn p f)))

/-- Small polynomials. -/
structure Typical (S : Finset R) (p : ℕ) (D δ : ℝ)
    (g : MvPolynomial (I × Fin m) R) : Prop where
  wt (e : Exps I m) (he : e ∈ g.support) (i : I) : |rowWt p i e - D| ≤ δ * D
  coeff_mem (e : Exps I m) : g.coeff e ∈ cost k S (δ * D)

/-- Simultaneous small image at one scale, for a bounded number of charts,
coeff generators, and elementary transformations in each path. -/
def AtScale (I : Type) [Fintype I] (m p : ℕ) (D : ℝ) (L : ℕ) (H δ : ℝ) : Prop :=
  ∀ (k : Type) [Field k] {R : Type} [CommRing R] [Nontrivial R] [Algebra k R]
    (S : Finset R) (_ : S.card ≤ L) {A : Type} [Fintype A] (_ : Fintype.card A ≤ L)
    (path : A → List (Module.End R (MvPolynomial (I × Fin m) R)))
    (_ : ∀ a, (path a).length ≤ L)
    (_ : ∀ a t, t ∈ path a → Move k S p D H t),
    ∃ f : MvPolynomial (I × Fin m) R, f ≠ 0 ∧ Typical k S p D δ f ∧
      ∀ a, ∃ g, Typical k S p D δ g ∧ (path a).prod g = f

/-- First take `m` large, then `T` large. -/
def LongJets : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℕ) (H : ℝ) (_ : 0 ≤ H) (δ : ℝ) (_ : 0 < δ),
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        AtScale I m p (T * (p : ℝ) ^ m) L H δ

end AbcDConjecture.Vojta.Geometry.Jacobian.Count
