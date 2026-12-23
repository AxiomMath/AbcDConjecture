/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Limit.Approximation
public import AbcDConjecture.Transcendence.Geo.Limit.Local
public import AbcDConjecture.Transcendence.Geo.Limit.Tower
public import AbcDConjecture.Transcendence.Geo.Scheme.FP
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Basic
import AbcDConjecture.Transcendence.Geo.Limit.Base
import AbcDConjecture.Transcendence.Geo.Limit.Defs
import Mathlib.Order.Filter.Basic

/-!
# Descent with a spreading property

A finitely presented morphism descends to sufficiently late stages. If its property
spreads along cartesian families, those stages can be chosen to preserve the property.
-/

@[expose] public section

open CategoryTheory _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry

namespace AbcDConjecture.Transcendence.Spread.Tower

universe u

variable {I : Type u} [Preorder I] [OrderTop I] [Stages I] {X : Tower I} [X.Good]

/-- A finitely presented morphism with a spreading property descends with that property. -/
lemma descendsWith_of_spreads (P : MorphismProperty Scheme.{u}) [Spreads P]
    {A : Scheme.{u}} {f : A ⟶ X.obj ⊤} [IsFP f] (hp : P f) :
    X.DescendsWith P f := by
  obtain ⟨i, hi, hi'⟩ := exists_stage_of_eventually (descendsWith_fp f).family
  obtain ⟨T, g, hg, hl, -, rfl, e⟩ := hi' hi
  cases e
  have := hg.good hl
  exact (DescendsWith.iff_after hi).mpr
    ((hg.spread P (fun j => (hl j).toLocallyOfFinitePresentation) hp).mono
      fun j hj => ⟨_, _, _, hl j, hg le_top, hj⟩)

end AbcDConjecture.Transcendence.Spread.Tower
