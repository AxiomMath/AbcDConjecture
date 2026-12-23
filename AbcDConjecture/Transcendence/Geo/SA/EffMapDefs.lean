/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.SA.EffDefs
public import AbcDConjecture.Transcendence.Geo.SA.Tactic

/-! # Bundled semialgebraic maps

`SAMap X Y` and `SAPoint X` are semialgebraic maps and points over the empty parameter set.
Their effective representations are `esa` and `esaC`, respectively.

Binder macros similar in spirit to `AbcDConjecture.Transcendence.MumfordTate.EffAG.Binders`.
-/

@[expose] public section

namespace AbcDConjecture

open AbcDConjecture
namespace Transcendence.Effective

open Geo

/-- A type equipped with effective semialgebraic descriptions. -/
scoped macro "ECODE " Xs:ident+ ", " t:term : term => do
  Xs.foldrM (init := t) fun X t =>
    `(ALL ($X:ident : Type) [SACode $X], $t)

/-- A semialgebraic object with an effective presentation. -/
scoped macro "ESA " Xs:ident+ ", " t:term : term => do
  Xs.foldrM (init := t) fun X t =>
    `(ALL ($X:ident : Type) [SACoord $X] [SACode $X],
        saData $X ⟶ₑ $t)

/-- A semialgebraic space with an effective presentation by a homeomorphism. -/
scoped macro "ESPACE " Xs:ident+ ", " t:term : term => do
  Xs.foldrM (init := t) fun X t =>
    `(ALL ($X:ident : Type) [TopologicalSpace $X] [SACoord $X] [SACode $X],
        spaceData $X ⟶ₑ $t)

/-- A map with an effective semialgebraic description. -/
scoped macro "SAINPUT " fs:ident+ " : " ty:term ", " t:term : term => do
  fs.foldrM (init := t) fun f t =>
    `(ALL $f:ident : $ty, esa $f ⟶ₑ $t)

noncomputable section

variable (X Y : Type) [SACoord X] [SACoord Y]

/-- Maps semialgebraic over the real algebraic numbers. -/
@[ext] structure SAMap where
  toFun : X → Y
  sa : SA ∅ toFun

/-- Points semialgebraic over the real algebraic numbers. -/
@[ext] structure SAPoint where
  val : X
  sa : SA.Const ∅ val

instance [SACode X] [SACode Y] : ERep (SAMap X Y) :=
  ⟨fun f => esa f.toFun⟩

instance [SACode X] : ERep (SAPoint X) :=
  ⟨fun x => esaC x.val⟩

variable {X Y}

instance : CoeFun (SAMap X Y) (fun _ => X → Y) := ⟨SAMap.toFun⟩
instance : CoeOut (SAPoint X) X := ⟨SAPoint.val⟩

attribute [sadef comp] SAMap.sa
attribute [sadef] SAPoint.sa

end
end Transcendence.Effective

end AbcDConjecture
