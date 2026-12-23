/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.PD.Defs
public import AbcDConjecture.Transcendence.Geo.Point.Cart
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import AbcDConjecture.Transcendence.Geo.Smooth.Rdim

/-! # Smoothness of products, and pairing with a section -/

public section
open CategoryTheory AbcDConjecture _root_.AlgebraicGeometry
namespace AbcDConjecture.AlgebraicGeometry.SFT

universe u
variable {S T : Scheme.{u}} {X Y : SFT S}

lemma Hom.smooth_π (f : X ⟶ Y) [Smooth f.hom] [Smooth Y.π] : Smooth X.π := by
  rw [← f.over]
  infer_instance

instance smooth_fst [Smooth Y.π] : Smooth (fst X Y).hom :=
  MorphismProperty.of_isPullback (P := @Smooth) (prod_pb X Y).flip inferInstance

instance smooth_snd [Smooth X.π] : Smooth (snd X Y).hom :=
  MorphismProperty.of_isPullback (P := @Smooth) (prod_pb X Y) inferInstance

instance smooth_prod [Smooth X.π] [Smooth Y.π] : Smooth (X.prod Y).π :=
  (fst X Y).smooth_π

end AbcDConjecture.AlgebraicGeometry.SFT
