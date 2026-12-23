/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Resolution.HorizontalCore
public import AbcDConjecture.Transcendence.Geo.Resolution.Journey
import AbcDConjecture.Transcendence.Geo.Ideal.Map
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Resolution.Run
import AbcDConjecture.Transcendence.Geo.Resolution.RunCore
import AbcDConjecture.Transcendence.Geo.Resolution.Scene
import AbcDConjecture.Transcendence.Geo.Smooth.SNCDefs
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Data.Set.Finite.Basic

/-!
# Adding horizontal labels

Apply gentle principalization outside the interior and add the horizontal divisors one at a time.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AbcDConjecture _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry _root_.CategoryTheory
open Scheme IdealSheafData
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData (comap_map)

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X : Scene k}

variable {ι : Type} {D : ι → U.IdealSheafData} {S : Set ι} {e : ι → ℕ} {b : ι}
  {T : Journey f V g X} {I : X.X.IdealSheafData}

namespace Journey.Labels

/-- The gentle principalization of the closure can be run away from the interior.
At the end the label extends as an additional wall. -/
lemma run [IsQuasiProjective f] (h : T.Labels D S e) (snc : (g ≫ f).SNC D)
    (hb : b ∉ S) (eq : I.comap T.j = D b)
    (r : Run True X I) :
    Horizontal f V g D (insert b S) := by
  induction r with
  | finish good =>
    exact h.add hb (h.closure snc hb eq good) (comap_map _ _)
  | step s suit _ ih =>
    obtain ⟨_, q⟩ := T.step s (fun u => suit.avoids _ (h.good snc hb eq u))
    exact ih (h.follows q) ((q.transform _).trans eq)

end Journey.Labels

/-- A vertical model can be extended to realize the selected horizontal SNC divisors. -/
lemma Vertical.horizontal [IsQuasiProjective f] (v : Vertical f V g)
    (snc : (g ≫ f).SNC D) (S : Set ι) : Horizontal f V g D S := by
  have := snc.finite
  refine Set.Finite.induction_on S S.toFinite ?_ ?_
  · obtain ⟨X, T, hT⟩ := v
    exact ⟨X, T, fun _ => 0, Set.injOn_empty _, by simp, by simp, by rwa [Set.image_empty]⟩
  · rintro b S hb _ ⟨X, T, e, h⟩
    exact h.run snc hb (comap_map _ _) (X.run True _)

end AbcDConjecture.Transcendence.Resolution
