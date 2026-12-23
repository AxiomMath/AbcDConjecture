/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Log.Family
public import AbcDConjecture.Transcendence.Geo.Log.StrictBasis
public import AbcDConjecture.Transcendence.Geo.Smooth.Defs
import AbcDConjecture.Transcendence.Geo.Smooth.Basic

/-! # Relative differentials of a strict smooth morphism

A coordinate chart gives a stalkwise basis consisting of the ordinary differentials
of its coordinates.
-/

@[expose] public section
noncomputable section

open AbcDConjecture AbcDConjecture.AlgebraicGeometry _root_.AlgebraicGeometry

namespace AbcDConjecture.Transcendence

namespace LogFam

open Module

variable {S : LogSch} (A : LogFam S) {x : A.X}

/-- A coordinate basis for the strict relative differentials. -/
def strictBasis (s : (A.π.log.stalk x).IsStrict) {ι : Type*} {z : ι → A.X.presheaf.stalk x}
    (c : A.π.hom.Chart x z) : Basis ι (A.X.presheaf.stalk x) (A.diff.stalk x).Omega :=
  c.formal.relBasis s

lemma strictBasis_apply (s : (A.π.log.stalk x).IsStrict) {ι : Type*} {z : ι → A.X.presheaf.stalk x}
    (c : A.π.hom.Chart x z) (i) :
    A.strictBasis s c i = (A.diff.stalk x).dx (z i) :=
  c.formal.relBasis_apply s i

end LogFam
end AbcDConjecture.Transcendence
