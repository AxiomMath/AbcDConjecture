/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Resolution.JourneyCore
import AbcDConjecture.Transcendence.Geo.Blowup.Projective
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Ideal.FG
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Proj.Projective
import AbcDConjecture.Transcendence.Geo.Resolution.Run
import AbcDConjecture.Transcendence.Geo.Resolution.Scene
import AbcDConjecture.Transcendence.Geo.Resolution.SceneBorder
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Projective journeys from a smooth ambient scheme

Projectivity and the ample unit locus survive a step avoiding the interior. A finite
principalization run then constructs a vertical resolution.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AbcDConjecture _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry _root_.CategoryTheory
open Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

namespace Journey

variable (T : Journey f V g X)

/-- A blowup whose center avoids the interior gives a new projective model of the same interior. -/
lemma step [IsQuasiProjective f] (s : Step X Y) (h : s.Avoids T.j) :
    ∃ T', T.Follows s T' := by
  obtain ⟨j, _, e, range⟩ := s.lift h
  have := T.qp
  have := s.blow.isProjective s.C.fg X.π
  let T' : Journey f V g Y := {
    p := s.f ≫ T.p
    over := by rw [Category.assoc, T.over, s.over]
    j := j
    comm := by rw [← Category.assoc, e, T.comm]
    interior := by rw [range, T.interior]; rfl
    ample := fun ha => by
      rw [range]
      refine (T.ample ha).blowup s.blow s.C.fg ?_
      rintro _ ⟨u, rfl⟩
      exact h u }
  exact ⟨T', h, e, rfl⟩

/-- Carry the interior through a principalization run until its complement is the wall locus. -/
private lemma from_open [IsQuasiProjective f] (T : Journey f V g X)
    {I : X.X.IdealSheafData} (r : Run False X I)
    (inv : ∀ x, X.Free ∅ x ∧ I.stalk x = ⊤ ↔ x ∈ Set.range T.j) :
    Vertical f V g := by
  induction r with
  | finish h =>
    exact ⟨_, T, fun x =>
      (and_iff_left ((Scene.good_normal x).mp (h x))).symm.trans (inv x)⟩
  | @step X Y I s suit _ ih =>
    obtain ⟨T', q⟩ := T.step s fun u => suit.avoids _ (.inl
      (((inv _).mpr (Set.mem_range_self u)).2))
    apply ih T'
    intro y
    rw [s.free_iff (by simp)]
    by_cases e : s.C.stalk (s.f y) = ⊤
    · rw [and_iff_left e, s.transform_off e, stalk_comap, map_top_iff, inv, q.mem_iff]
    · exact iff_of_false (fun h => e h.1.2) (fun h => e (q.off h))

end Journey

/-- An open immersion into a smooth quasi-projective scheme admits a vertical resolution. -/
lemma vertical_open (f : B ⟶ Sp k) [IsQuasiProjective f] [Smooth f]
    (a : U ⟶ B) [IsOpenImmersion a] : Vertical f (Set.range a) a := by
  have : QuasiCompact f := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace f
  let T : Journey f (Set.range a) a (Scene.trivialBorder f) := {
    p := 𝟙 B
    proj := inferInstanceAs (IsProjective (𝟙 B))
    op := inferInstanceAs (IsOpenImmersion a)
    over := Category.id_comp f
    j := a
    comm := Category.comp_id a
    interior := rfl
    ample := id }
  let I : B.IdealSheafData :=
    vanishingIdeal ⟨_, a.opensRange.isOpen.isClosed_compl⟩
  apply T.from_open ((Scene.trivialBorder f).run False I)
  intro x
  rw [Scene.free_empty, and_iff_right (Scene.bare_trivialBorder f x)]
  have h : x ∉ Set.range a ↔ I.stalk x ≠ ⊤ := mem_support_iff_stalk_ne_top I
  exact (not_iff_not.mp h).symm

end AbcDConjecture.Transcendence.Resolution
