/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Blowup.AmpleUnit
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Resolution.RunCore
public import AbcDConjecture.Transcendence.Geo.Resolution.Scene
import AbcDConjecture.Transcendence.Geo.Blowup.Basic
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Proj.Projective
import AbcDConjecture.Transcendence.Geo.Resolution.Border
import AbcDConjecture.Transcendence.Geo.Resolution.Move
import AbcDConjecture.Transcendence.Geo.Resolution.SceneBorder
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Data.Set.Image

/-!
# The interior of a projective resolution model

A journey is a sequence of blowups. Open immersions lift away from a blowup's center; the interior
and wall ideals are tracked along the sequence.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AbcDConjecture _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry _root_.CategoryTheory
open Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

/-- A projective model in progress over a base `B`, with interior `U` via
the specified map `g`. The interior is the full preimage of `V`. -/
structure Journey (f : B ⟶ Sp k) (V : Set B) (g : U ⟶ B) (X : Scene k) where
  p : X.X ⟶ B
  [proj : IsProjective p]
  over : p ≫ f = X.π
  j : U ⟶ X.X
  [op : IsOpenImmersion j]
  comm : j ≫ p = g
  interior : Set.range j = p ⁻¹' V
  ample : AmpleUnit V → AmpleUnit (Set.range j)

attribute [instance] Journey.proj Journey.op

namespace Step

variable (s : Step X Y) {y : Y.X}

/-- The center avoids the image of `j`. -/
def Avoids (j : U ⟶ X.X) : Prop := ∀ u, s.C.stalk (j u) = ⊤

lemma lift {j : U ⟶ X.X} [IsOpenImmersion j] (h : s.Avoids j) :
    ∃ j' : U ⟶ Y.X, IsOpenImmersion j' ∧ j' ≫ s.f = j ∧
      Set.range j' = s.f ⁻¹' Set.range j := by
  have := s.blow.isIso_restrict j.opensRange (by
    rintro _ ⟨u,rfl⟩ hu
    exact (mem_support_iff_stalk_ne_top _).mp hu (h u))
  let i := j.isoOpensRange.hom ≫ inv (s.f ∣_ j.opensRange)
  let W := s.f ⁻¹ᵁ j.opensRange
  refine ⟨i ≫ W.ι, inferInstance, ?_, ?_⟩
  · unfold i W
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      j.isoOpensRange_hom_ι]
  · change Set.range (W.ι ∘ i) = _
    rw [Set.range_comp, i.surjective.range_eq, Set.image_univ, W.range_ι]
    rfl

lemma wall_off (e : s.C.stalk (s.f y) = ⊤) (i : ℕ) :
    (Y.wall i).stalk y = ((X.wall i).comap s.f).stalk y := by
  rw [stalk_comap]
  exact (s.cross y).map_passive e i

lemma transform_off (e : s.C.stalk (s.f y) = ⊤) (I : X.X.IdealSheafData) :
    (s.transform I).stalk y = (I.comap s.f).stalk y := by
  rw [transform_stalk, stalk_comap]
  exact (s.move y).strict_passive e

end Step

/-- Off all the walls except possibly those in `H`. -/
def Scene.Free (X : Scene k) (H : Set ℕ) (x : X.X) : Prop :=
  ∀ i, i ∉ H → (X.wall i).stalk x = ⊤

lemma Scene.free_empty (X : Scene k) (x : X.X) :
    X.Free ∅ x ↔ (X.border x).Bare :=
  ⟨fun h i => h i (by simp), fun h i _ => h i⟩

lemma Step.free_iff (s : Step X Y) {H : Set ℕ} (h : X.n ∉ H) (y : Y.X) :
    Y.Free H y ↔ X.Free H (s.f y) ∧ s.C.stalk (s.f y) = ⊤ := by
  constructor
  · intro hy
    have e := hy _ h
    rw [s.exceptional_wall, Step.exceptional, stalk_comap, map_top_iff] at e
    refine ⟨fun i hi => ?_,e⟩
    have e' := hy _ hi
    rwa [s.wall_off e, stalk_comap, map_top_iff] at e'
  · rintro ⟨hx,e⟩ i hi
    rw [s.wall_off e, stalk_comap, map_top_iff]
    exact hx _ hi

namespace Journey

variable (T : Journey f V g X) {H : Set ℕ}

include T in
lemma qp [IsQuasiProjective f] : IsQuasiProjective X.π := by
  have := IsProjective.isQuasiProjective T.p
  rw [← T.over]
  infer_instance

lemma base : T.j ≫ X.π = g ≫ f := by rw [← T.over, ← Category.assoc, T.comm]

def Complete (H : Set ℕ) : Prop :=
  ∀ x, X.Free H x ↔ x ∈ Set.range T.j

lemma bare_iff (h : T.Complete ∅) (x : X.X) :
    (X.border x).Bare ↔ x ∈ Set.range T.j := (X.free_empty x).symm.trans (h x)

structure Follows (s : Step X Y) (T' : Journey f V g Y) : Prop where
  avoids : s.Avoids T.j
  comm : T'.j ≫ s.f = T.j
  p : T'.p = s.f ≫ T.p

namespace Follows

variable {T} {s : Step X Y} {T' : Journey f V g Y} (q : T.Follows s T')

include q

lemma mem_iff (y : Y.X) :
    y ∈ Set.range T'.j ↔ s.f y ∈ Set.range T.j := by
  rw [T.interior, T'.interior, q.p]; rfl

lemma off {y : Y.X} (hy : y ∈ Set.range T'.j) :
    s.C.stalk (s.f y) = ⊤ := by
  obtain ⟨u,e⟩ := (q.mem_iff y).mp hy
  rw [← e]
  exact q.avoids u

lemma complete (h : T.Complete H) (hn : X.n ∉ H) : T'.Complete H := by
  intro y
  rw [s.free_iff hn, h, ← q.mem_iff]
  exact ⟨And.left,fun hy => ⟨hy,q.off hy⟩⟩

lemma transform (I : X.X.IdealSheafData) :
    (s.transform I).comap T'.j = I.comap T.j := by
  rw [← q.comm, comap_comp]
  refine ext_stalk fun u => ?_
  rw [stalk_comap, stalk_comap, s.transform_off (q.off (Set.mem_range_self u))]

lemma wall (i : ℕ) :
    (Y.wall i).comap T'.j = (X.wall i).comap T.j := by
  rw [← q.comm, comap_comp]
  refine ext_stalk fun u => ?_
  rw [stalk_comap, stalk_comap, s.wall_off (q.off (Set.mem_range_self u))]

end Follows

end Journey

/-- Goal before adding horizontal labels. -/
def Vertical (f : B ⟶ Sp k) (V : Set B) (g : U ⟶ B) : Prop :=
  ∃ (X : Scene k) (T : Journey f V g X), T.Complete ∅

end AbcDConjecture.Transcendence.Resolution
