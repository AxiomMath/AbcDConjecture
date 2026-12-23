/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Rational sections of line bundles

On an integral scheme, a rational section in the chosen generic framing is an element of the
function field. The coefficient `L.coeff x` changes from that framing to the stalk framing at `x`.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry AbcDConjecture

namespace AbcDConjecture.AlgebraicGeometry.Scheme

variable (X : Scheme.{0}) [IsIntegral X]

/-- The image of the local ring at a point inside the function field. -/
def fnLocal (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

/-- The image of a stalk element belongs to the corresponding local subring. -/
lemma toFn_mem (x : X) (a : X.presheaf.stalk x) :
    algebraMap (X.presheaf.stalk x) X.functionField a ∈ fnLocal X x :=
  ⟨a, rfl⟩

end AbcDConjecture.AlgebraicGeometry.Scheme

namespace AbcDConjecture.Transcendence.LineBundle

variable {X : Scheme.{0}} [IsIntegral X] (L : X.Line)

/-- A rational section `f` in the generic framing is represented at `x` by `L.coeff x * f`. -/
def coeff (x : X) : X.functionField :=
  let u := (L.exists_frame' x).choose.val
  algebraMap (X.presheaf.stalk x) X.functionField (u x) / X.atGen u

/-- A rational section is regular at `x` if its stalk coordinate belongs to the local subring. -/
def Regular (x : X) (f : X.functionField) : Prop :=
  L.coeff x * f ∈ X.fnLocal x

end AbcDConjecture.Transcendence.LineBundle
