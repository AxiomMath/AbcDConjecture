/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Smooth.RingDefs
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Scheme

/-! # Local coordinate systems and smoothness

The predicates at a point combine locally finite presentation with formal
smoothness or formal étaleness on stalks. The corresponding global predicates
are `AlgebraicGeometry.Smooth` and `AlgebraicGeometry.Etale`.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture

open AbcDConjecture _root_.AlgebraicGeometry
open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {ι : Type*}

/-- Locally of finite presentation at a point. -/
def FPAt (f : X ⟶ S) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ LocallyOfFinitePresentation (U.ι ≫ f)

/-- Smooth at a point. -/
structure SmoothAt (f : X ⟶ S) (x : X) : Prop where
  fpAt : f.FPAt x
  formal : (f.stalkMap x).hom.FormallySmooth

/-- Étale at a point. -/
structure EtaleAt (f : X ⟶ S) (x : X) : Prop where
  fpAt : f.FPAt x
  formal : (f.stalkMap x).hom.FormallyEtale

/-- Smoothness with a (possibly partial) relative coordinate system. -/
structure Coord (f : X ⟶ S) (x : X) (z : ι → X.presheaf.stalk x) : Prop where
  fpAt : f.FPAt x
  formal : (f.stalkMap x).hom.FormalCoord z

/-- Smoothness with a full relative coordinate system. -/
structure Chart (f : X ⟶ S) (x : X) (z : ι → X.presheaf.stalk x) : Prop where
  fpAt : f.FPAt x
  formal : (f.stalkMap x).hom.FormalChart z

/-- Relative dimension (used at smooth points). -/
def rdim (f : X ⟶ S) (x : X) : ℕ :=
  (f.stalkMap x).hom.rdim

end AlgebraicGeometry.Scheme.Hom

end AbcDConjecture
