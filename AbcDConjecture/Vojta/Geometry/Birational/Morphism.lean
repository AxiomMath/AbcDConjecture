/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Iso

/-!
# Birational morphisms
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta

universe u
variable {X Y : Scheme.{u}}

/-- The morphism identifies dense opens of the source and target. -/
def Birat (f : X ⟶ Y) : Prop :=
  ∃ (U : Scheme.{u}) (i : U ⟶ X),
    IsOpenImmersion i ∧ IsDominant i ∧ IsOpenImmersion (i ≫ f) ∧ IsDominant (i ≫ f)

namespace Geometry

/-- The largest open subset of the target over which `f` is an isomorphism. -/
def isoLocus (f : X ⟶ Y) : Y.Opens :=
  ⨆ (U : Y.Opens) (_ : IsIso (f ∣_ U)), U

end Geometry

end AbcDConjecture.Vojta
