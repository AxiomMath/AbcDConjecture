/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import AbcDConjecture.Transcendence.Tensor.Layout

/-!
# Restrictions with entries in a fixed subring

An integral restriction is a `Layout.Res` whose kernel factors over a prescribed subring.
For example, the subring can be the integral elements at a finite place.
-/

@[expose] public section

namespace AbcDConjecture.Transcendence.Tensor.Layout

/-- Restriction via a pure kernel over `R`. As for `Res`, the intended formats are finite. -/
def IRes {K S X Y : Type} [CommRing K] (R : Subring K)
    (L : Layout S X) (T : X → K) (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → R, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x, y)

end AbcDConjecture.Transcendence.Tensor.Layout
