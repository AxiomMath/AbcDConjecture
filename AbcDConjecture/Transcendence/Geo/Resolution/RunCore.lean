/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Resolution.Scene
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Ideal.Colon
import AbcDConjecture.Transcendence.Geo.Ideal.FG
import AbcDConjecture.Transcendence.Geo.Resolution.Border
import AbcDConjecture.Transcendence.Geo.Resolution.Move
import AbcDConjecture.Transcendence.Geo.Resolution.Place
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Finite runs of controlled transforms

The exceptional ideal, the controlled transform with marking one, and the
specification of finite runs, independently of the termination algorithm.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Resolution

local notation "van " a:arg => Ideal.span ({a} : Set _)

variable {k : Type} [Field k] [CharZero k]

open AbcDConjecture _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry
open Scheme IdealSheafData

variable {X Y : Scene k} {gentle : Prop} {I : X.X.IdealSheafData}

/-- Point where no more steps are necessary. -/
def Scene.Good (X : Scene k) (gentle : Prop) (I : X.X.IdealSheafData) (x : X.X) : Prop :=
  I.stalk x = ⊤ ∨
    (gentle ∧ ∃ t : (X.place x).A, t ∈ I.stalk x ∧ Meets (X.border x) ∅ (van t) 1)

lemma Scene.good_normal (x : X.X) :
    X.Good False I x ↔ I.stalk x = ⊤ := by simp [Good]

namespace Step

variable (s : Step X Y)

/-- The exceptional ideal. -/
def exceptional : Y.X.IdealSheafData := s.C.comap s.f

/-- Controlled transform with marking one. -/
def transform (I : X.X.IdealSheafData) : Y.X.IdealSheafData :=
  (I.comap s.f).quotBy s.exceptional

lemma exceptional_stalk (y : Y.X) :
    s.exceptional.stalk y = (s.move y).E := stalk_comap ..

lemma exceptional_wall : Y.wall X.n = s.exceptional := by
  rw [s.walls, Scene.newWall, ite_eq_left rfl]
  rfl

lemma transform_stalk (I : X.X.IdealSheafData) (y : Y.X) :
    (s.transform I).stalk y = (s.move y).strict (I.stalk (s.f y)) := by
  rw [transform, stalk_quotBy _ s.exceptional.fg, stalk_comap, exceptional_stalk]
  rfl

structure Suitable (gentle : Prop) (I : X.X.IdealSheafData) : Prop where
  le : I ≤ s.C
  avoids : ∀ x, X.Good gentle I x → s.C.stalk x = ⊤
  shield : ∀ x, s.C.stalk x ≠ ⊤ → (X.border x).Bare →
    Neat (P := X.place x) (I.stalk x) → s.C.stalk x = I.stalk x

end Step

/-- There is a finite run ending in the good condition everywhere. -/
inductive Run (gentle : Prop) : (X : Scene k) → X.X.IdealSheafData → Prop
  | finish {X : Scene k} {I : X.X.IdealSheafData}
      (h : ∀ x, X.Good gentle I x) : Run gentle X I
  | step {X Y : Scene k} {I : X.X.IdealSheafData}
      (s : Step X Y) (h : s.Suitable gentle I)
      (rest : Run gentle Y (s.transform I)) : Run gentle X I

end AbcDConjecture.Transcendence.Resolution
