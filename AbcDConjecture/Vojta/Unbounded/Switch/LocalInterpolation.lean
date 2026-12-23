/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Switch.AsymptoticBounds
public import AbcDConjecture.Vojta.Unbounded.Switch.BoundedHeightField
public import AbcDConjecture.Vojta.Unbounded.Switch.GeneratedExpressions
public import AbcDConjecture.Vojta.Unbounded.Switch.Interpolation
public import AbcDConjecture.Vojta.Unbounded.Switch.ProjectiveLineSpecialization
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.Filter.Cocardinal
public import Mathlib.Order.Filter.Defs

/-!
# Local interpolation principle: analytic part

In the stage field of generic sequences of moderate height, the logarithmic Jacobians are field
elements; the interpolation hypotheses concern these elements alone.

At a switch, a violation of (JT) for a source list would transfer to a
violation for an interpolated target list, supplemented by finitely many
lower-level Jacobians chosen to compensate for new places where integrality
or determinant-unit conditions fail.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Switch

open Filter

namespace Stage

variable {I : Type} {s : Stage} {J : Finset s.K}

/-- Given states `σ` at the source list, the functions `g j`
interpolate at the states and repeat state `a` at infinity. -/
def AtStates (σ : J → Bool) (a : Bool) (g : J → s.K → s.K) : Prop :=
  (∀ j, Specializes (some (state (σ j))) (g j) j) ∧
  (∀ j, σ j = a → Specializes none (g j) j)

/-- The pulled-back Jacobians `g j t / (t − state)` include a last coordinate `t − state`. The
target bound on the extended tuple `(y,t)` allows any finite selection from `Z` in addition to
that list. -/
def SwitchTo (x : I → s.K) (σ : J → Bool) (g : J → s.K → s.K) (t : s.K) : Prop :=
  ∃ (y : I → s.K) (d : s.K) (Z : Set s.K), d ≠ 0 ∧ Pays x t (extend y t) d Z ∧
    ∀ L : Finset s.K, ↑L ⊆ Z → ∃ T : Finset s.K,
      L ⊆ T ∧ (∀ j, ∃ z ∈ T, d * z = g j t / (t - state (σ j))) ∧
      Good (extend y t) T

/-- Switch principle. -/
def CanSwitch (s : Stage) : Prop :=
  ∀ {I : Type} [Fintype I] {x : I → s.K} {J : Finset s.K}, (∀ j ∈ J, j ≠ 0) →
    ∀ σ : J → Bool,
      (∀ a, ∃ g, AtStates σ a g ∧ ∀ᶠ t in cocountable, SwitchTo x σ g t) →
      Good x J

end Stage
end AbcDConjecture.Vojta.Unbounded.Switch
