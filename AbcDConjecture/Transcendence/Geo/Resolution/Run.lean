/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Resolution.RunCore
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Resolution.Algorithm
import AbcDConjecture.Transcendence.Geo.Resolution.Border
import AbcDConjecture.Transcendence.Geo.Resolution.Contact
import AbcDConjecture.Transcendence.Geo.Resolution.Family
import AbcDConjecture.Transcendence.Geo.Resolution.Filtration
import AbcDConjecture.Transcendence.Geo.Resolution.Move
import AbcDConjecture.Transcendence.Geo.Resolution.Problem
import AbcDConjecture.Transcendence.Geo.Resolution.Scene
import AbcDConjecture.Transcendence.Geo.Resolution.Spread
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Existence of finite runs

The algorithm yields principalization and its gentle variant by solving a problem with
marking one and zero ambient ideal.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Resolution

local notation "van " a:arg => Ideal.span ({a} : Set _)

variable {k : Type} [Field k] [CharZero k]

open AbcDConjecture _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry
open Scheme IdealSheafData

variable {X Y : Scene k} {gentle : Prop} {I : X.X.IdealSheafData}

section

private def start (I : X.X.IdealSheafData) : Sys X 1 :=
  fun x => ⟨⊥, I.stalk x, bot_le⟩

private lemma good (x : X.X) :
    X.Good gentle I x ↔ ¬ (start I x).Bad (X.border x) gentle := by
  have fit : Fits (X.border x) ∅ (start I x).H 0 := fits_bot
  constructor
  · rintro (e|⟨g,t,ht,h⟩)
    · exact fun bad => bad.1.proper_I e
    · exact Problem.Contact.not_bad
        ⟨t,ht,by change Meets _ _ (⊥ ⊔ _) _; rw [bot_sup_eq]; exact h⟩ fit g rfl
  · intro hn
    by_cases e : I.stalk x = ⊤
    · exact .inl e
    have hit : (start I x).Hit :=
      ((start I x).accept_one_iff).mpr (IsLocalRing.le_maximalIdeal e)
    have g : gentle := by_contra fun hg => hn ⟨hit, fun H => (hg H).elim⟩
    obtain ⟨t,ht,h⟩ := Problem.contact_of_not_bad fit hn
    exact .inr ⟨g,t,ht,by rw [← bot_sup_eq (van t)]; exact h⟩

private lemma start_turn (s : Step X Y) (I : X.X.IdealSheafData) (y : Y.X) :
    (start I (s.f y)).turn (s.move y) = start (s.transform I) y := by
  refine Problem.ext (s.move y).strict_bot ?_
  change (s.move y).ctrl ⊥ 1 (I.stalk (s.f y)) = (s.transform I).stalk y
  unfold Move.ctrl
  rw [s.transform_stalk, (s.move y).strict_bot, bot_sup_eq, pow_one]
  rfl

private lemma of_solved {L : Family X 1} (solve : L.Solved gentle)
    (hL : ∀ x, L.has x (start I x)) :
    Run gentle X I := by
  induction solve with
  | finish done => exact .finish (fun x => (good x).mpr (done _ _ (hL x)))
  | step s ok _ ih =>
    refine .step s ⟨?_,?_,?_⟩ (ih (fun y => ⟨_,hL _,start_turn s _ y⟩))
    · exact (le_iff_stalk ..).mpr fun x => (ok _ _ (hL x)).accept.sub
    · exact fun x g => by_contra fun ne =>
        (good x).mp g ((ok _ _ (hL x)).bad ne)
    · exact fun x ne hb hn => (ok _ _ (hL x)).shield hb ne _
        ⟨hn,bot_le,(fil_one bot_le).symm⟩

end

/-- The principalization algorithm (`gentle := False`) and
the variant used for extending horizontal borders (`gentle := True`). -/
theorem Scene.run (X : Scene k) (gentle : Prop) (I : X.X.IdealSheafData) :
    Run gentle X I := by
  let L : Family X 1 := ⟨fun x p => p = start I x⟩
  have v : L.Valid ∅ 0 := by
    refine ⟨Finset.empty_subset _, ?_, ?_, ?_⟩
    · rintro x _ rfl; exact fits_bot
    · rintro x _ _ rfl rfl; rfl
    · intro x
      exact ⟨start I, Filter.Eventually.of_forall (fun _ => rfl),
        Spread.bot, Spread.stalk I⟩
  exact of_solved (v.solved (fun _ => rfl)) (fun _ => rfl)

end AbcDConjecture.Transcendence.Resolution
