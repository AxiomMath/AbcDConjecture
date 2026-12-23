/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Switch.GeneratedExpressions
public import AbcDConjecture.Vojta.Unbounded.Switch.ProjectiveLineSpecialization
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Multiset.Defs
public import Mathlib.Order.Filter.Cocardinal
public import Mathlib.Order.Filter.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Interpolation for a single switch move

An interpolation family for the logarithmic Jacobian of a single generated move.

The tuples `y = g_t(x)` and determinant factors `Δ` have prescribed specializations at `0`, `1`,
and infinity for each state `a`. At a new place an auxiliary generated chart satisfies a strict
valuation inequality that pays the pullback cost.
-/

@[expose] public section

namespace AbcDConjecture.Vojta.Unbounded.Switch

open Filter

variable {I K : Type} [Field K] [CharZero K]

/-- Condition covering new places. `y` is the full target tuple (including the
parameter). A valuation merits attention when some entry acquires a pole,
or $\Delta$ is not a unit. `t` is assumed integral along with `x`. -/
def Pays (x : I → K) (t : K) (y : Option I → K) (Δ : K) (helpers : Set K) : Prop :=
  ∀ O : ValuationSubring K, (∀ q, algebraMap ℚ K q ∈ O) →
    (∀ i, x i ∈ O) → t ∈ O →
    (O.valuation Δ ≠ 1 ∨ ∃ i, y i ∉ O) →
    ∃ j ∈ helpers, 1 < O.valuation (Δ * j)

/-- Requested specializations. -/
def Endpoints (a : Bool) (f : K → K) (x y : K) : Prop :=
  Specializes (some 0) f x ∧ Specializes (some 1) f y ∧
    Specializes none f (if a then y else x)

variable [DecidableEq I] [Fintype I]

/-- All expressions generated strictly below the current level. -/
def helpers (n : ℕ) (y : I → K) : Set K :=
  {j | ∃ l, Generated y j l ∧ ∀ m ∈ l, m < n}

/-- A family interpolating a level-`n` move from `x` to `z` with factor `d`. Generic means
cocountable. Specialization at zero gives algebraic independence of the extended target tuple
at a generic parameter. -/
def Interpolation (x z : I → K) (d : K) (n : ℕ) : Prop :=
  ∀ a : Bool, ∃ (y : K → I → K) (Δ : K → K),
    (∀ i, Endpoints a (fun t => y t i) (x i) (z i)) ∧
    Endpoints a Δ 1 d ∧
    ∀ᶠ t in cocountable, AlgebraicIndependent ℚ (extend x t) →
      AlgebraicIndependent ℚ (extend (y t) t) → Δ t ≠ 0 →
      Pays x t (extend (y t) t) (Δ t) (helpers n (extend (y t) t))

end AbcDConjecture.Vojta.Unbounded.Switch
