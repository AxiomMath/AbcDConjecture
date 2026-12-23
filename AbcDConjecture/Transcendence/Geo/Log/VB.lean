/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Log.StrictSmooth
public import AbcDConjecture.Transcendence.Geo.Log.FormsSh
public import AbcDConjecture.Transcendence.Geo.QC.Defs
import AbcDConjecture.Transcendence.Geo.QC.Finite
import AbcDConjecture.Transcendence.Geo.Smooth.Criterion

/-! # The bundle of relative differentials for a strict smooth morphism -/

public section

namespace AbcDConjecture.Transcendence.LogFam

open AbcDConjecture AbcDConjecture.AlgebraicGeometry _root_.AlgebraicGeometry
open CategoryTheory Topology Filter

variable {S : LogSch} (A : LogFam S)

lemma freeAt_of_strict {x : A.X}
    (h : ∀ᶠ y in 𝓝 x, (A.π.log.stalk y).IsStrict)
    (sm : A.π.hom.SmoothAt x) :
    A.diff.omega.FreeAt x (Fin (A.π.hom.rdim x)) := by
  obtain ⟨z,r,c⟩ := sm.exists_chart_raw
  refine ModSh.freeAt_iff_basis.mpr
    ⟨fun i y => (A.diff.stalk y).dx (z i y), ?_, ?_⟩
  · intro i
    exact A.diff.map_dx.regAt (A.X.regAt_𝒪.mpr (r i))
  · filter_upwards [c.eventually z r, h] with y c h
    exact ⟨A.strictBasis h c, A.strictBasis_apply h c⟩

end AbcDConjecture.Transcendence.LogFam
