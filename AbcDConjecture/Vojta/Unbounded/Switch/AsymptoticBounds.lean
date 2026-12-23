/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.LocalPenalty
public import AbcDConjecture.Vojta.Unbounded.Switch.BoundedHeightField
public import AbcDConjecture.Vojta.Unbounded.Switch.GeneratedExpressions
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! # Asymptotic bounds -/

@[expose] public section
noncomputable section
namespace AbcDConjecture.Vojta.Unbounded.Switch.Stage

open AbcDConjecture.Vojta.Geometry AbcDConjecture.Transcendence.Arith Filter

variable {s : Stage} {I : Type}

/-- Admissible test sets. They eventually include the places over any
fixed prime, as well as the poles of the tuple. This is convenient for
transferring exact valuative inequalities applied outside these sets. -/
structure Admissible (x : I → s.K) (S : ∀ i, Finset (Place (s.F i))) : Prop where
  exhaust (p : Option Nat.Primes) : ∀ᶠ i in s.u, ∀ v, v.base = p → v ∈ S i
  poles : ∀ᶠ i in s.u, ∀ v : Place (s.F i), v ∉ S i → ∀ k, v.abv (s.ev (x k) i) ≤ 1
  small : ∃ C : ℝ, ∀ᶠ i in s.u, (∑ v ∈ S i, v.weight * ArithmeticJacobian.step v) ≤ C * s.H i

/-- Asymptotic joint radical bound for a finite set of expressions with independent placewise
choices. -/
def Good (x : I → s.K) (J : Finset s.K) : Prop :=
  ∀ (S : ∀ i, Finset (Place (s.F i))), Admissible x S →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.u, ∀ j : Place (s.F i) → s.K,
    (∀ v, j v ∈ J) →
      (∑ v ∈ S i, v.weight *
        (Real.log (v.abv (s.ev (j v) i)) - ArithmeticJacobian.step v)) ≤ ε * s.H i

/-- The asymptotic Jacobian estimate restricted to separated expressions. -/
def SeparatedJacobianBound (s : Stage) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I → s.K), AlgebraicIndependent ℚ x →
    ∀ J, (∀ j ∈ J, Separated x j) → Good x J

/-- The asymptotic Jacobian estimate for expressions obtained by the permitted moves. -/
def GeneratedJacobianBound (s : Stage) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I → s.K), AlgebraicIndependent ℚ x →
    ∀ J, (∀ j ∈ J, ∃ l, Generated x j l) → Good x J

end AbcDConjecture.Vojta.Unbounded.Switch.Stage
