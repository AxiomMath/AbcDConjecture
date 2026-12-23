/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Log.DiffSh
public import AbcDConjecture.Transcendence.Geo.Log.LogSch
public import Mathlib.CategoryTheory.Category.Basic
import AbcDConjecture.Transcendence.Geo.ModSh.Map
import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Relative logarithmic differentials of a family

The map to the base determines the relative differential presentation. A morphism
of families respects these presentations, even when the base changes.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (comp_rawMap map𝒪 rawMap)

namespace AbcDConjecture.Transcendence.LogFam

variable {S T : LogSch} {A : LogFam S} {B : LogFam T} {u : S ⟶ T}

/-- The relative logarithmic differential presentation of a family over `S`. -/
abbrev diff (A : LogFam S) : DiffSh A.total.log := .rel A.π.log

/-- The square of a family morphism sends relative constants to relative constants. -/
lemma Map.allows (f : A.Map B u) : B.diff.Allows A.diff f.hom.log := by
  apply DiffSh.allows_rel (φ := B.π.log) (ψ := f.hom.log)
  · intro s
    have h := congrArg (fun k : A.total ⟶ T => rawMap k.hom s) f.w
    simp only [LogSch.comp_hom, comp_rawMap, RingHom.comp_apply] at h
    change A.diff.IsConst (rawMap f.hom.hom (rawMap B.π.hom s))
    rw [h]
    exact DiffSh.rel_const A.π.log ((map𝒪 u.hom).rawMap s)
  · intro s
    have h := congrArg (fun k : A.total ⟶ T => k.rawMap s) f.w
    simp only [LogSch.comp_rawMap, MonoidHom.comp_apply] at h
    change A.diff.IsLogConst (f.hom.rawMap (B.π.rawMap s))
    rw [h]
    exact DiffSh.rel_logConst A.π.log (u.rawMap s)

end AbcDConjecture.Transcendence.LogFam
