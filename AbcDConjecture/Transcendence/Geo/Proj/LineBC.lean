/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.LinePull
public import AbcDConjecture.Transcendence.Geo.ModSh.BC

/-!
# Line bundle pullback is base change of modules
-/

public section

namespace AbcDConjecture

open AbcDConjecture
namespace Transcendence

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
variable {f : C(X, Y)} (φ : RingSh.Map (TopSite.map f) S R)

theorem RingSh.Map.isBC_mapLine (L : LineBundle S) :
    (φ.mapLine L).IsBC := φ.isBC_toMod

end Transcendence

end AbcDConjecture
