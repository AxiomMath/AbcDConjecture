/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Limit.Base
public import AbcDConjecture.Transcendence.Geo.Scheme.FP

/-! # Finite presentation and approximation on towers

An approximation descends a finitely presented scheme over the limiting scheme to a stage.
-/

@[expose] public section

open Filter CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry

namespace AbcDConjecture.Transcendence.Spread

universe u

lemma Tower.Cartesian.good {I : Type u} [Preorder I] [OrderTop I] [Stages I]
    {X Y : Tower I} {f : ∀ i, X.obj i ⟶ Y.obj i} (hf : X.Cartesian Y f) [Y.Good]
    (hfp : ∀ i, IsFP (f i)) : X.Good :=
  hf.good_of_qcqs (fun _ => inferInstance) fun _ => inferInstance

instance : Spreads @IsFP where
  eventually _ _ _ := .of_forall fun _ => .mk

/-- Every finitely presented scheme over the limit descends. -/
class Approximation : Prop where
  descends {I : Type u} [Preorder I] [OrderTop I] [Stages I]
    (S : Tower I) [S.Good] {X : Scheme.{u}} (f : X ⟶ S.obj ⊤) [IsFP f] :
    ∀ᶠ i in stages I, ∃ (Y : Scheme.{u}) (g : Y ⟶ S.obj i) (a : X ⟶ Y),
      IsFP g ∧ IsPullback a f g (S.map le_top)

end AbcDConjecture.Transcendence.Spread
