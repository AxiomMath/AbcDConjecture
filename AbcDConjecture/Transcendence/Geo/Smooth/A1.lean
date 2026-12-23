/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Ideal.HasGenerator
public import AbcDConjecture.Transcendence.Geo.Ideal.AffineSpace
public import AbcDConjecture.Transcendence.Geo.Smooth.SNCBasic

/-! # The affine line as affine space. Coordinate divisors.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture

open AbcDConjecture _root_.AlgebraicGeometry
open CategoryTheory

namespace AlgebraicGeometry

universe u

open Scheme

namespace AffineSpace

open _root_.AlgebraicGeometry.AffineSpace

variable {ι : Type u}

lemma snc_coordIdeal (ι : Type u) [Finite ι] (S : Scheme.{u}) :
    (𝔸(ι; S) ↘ S).SNC (coordIdeal S) :=
  Hom.snc_iff.mpr fun x => .of_coord
    (fun _ => (fg_coordIdeal _ _).fgAt _) (chart x).coord
    Subtype.val_injective (fun _ => stalk_coordIdeal ..)

end AffineSpace

end AlgebraicGeometry

end AbcDConjecture
