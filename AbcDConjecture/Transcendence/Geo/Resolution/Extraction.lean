/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Resolution.ExtractionCore
public import AbcDConjecture.Transcendence.Geo.Resolution.Journey
import AbcDConjecture.Transcendence.Geo.Ideal.Map
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Resolution.Run
import AbcDConjecture.Transcendence.Geo.Resolution.RunCore
import AbcDConjecture.Transcendence.Geo.Resolution.Scene
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Topology.Connected.Basic

/-!
# Extracting a model at the first hit

Use a principalization run to find the first center that meets a chosen closed subscheme
of the interior.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AbcDConjecture _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry _root_.CategoryTheory
open Scheme IdealSheafData
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData (comap_map)

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {X : Scene k}

namespace Journey

variable {W : Scheme.{0}} {a : W ⟶ B}

private lemma extract_run [ConnectedSpace U] [Smooth (a ≫ f)] [IsQuasiProjective f]
    (i : U ⟶ W) [IsClosedImmersion i] [Smooth (i ≫ a ≫ f)]
    {I : X.X.IdealSheafData} (r : Run False X I)
    (T : Journey f V a X) (hT : T.Complete ∅)
    (e : I.comap T.j = i.ker) :
    Vertical f V (i ≫ a) := by
  induction r with
  | finish h =>
    obtain ⟨u⟩ := (inferInstance : Nonempty U)
    exact ((mem_range_iff_ker_stalk_ne_top i _).mp (Set.mem_range_self u) (by
      rw [← e, stalk_comap, (Scene.good_normal _).mp (h _), Ideal.map_top])).elim
  | step s suit _ ih =>
    by_cases avoids : s.Avoids T.j
    · obtain ⟨T', q⟩ := T.step s avoids
      exact ih T' (q.complete hT (by simp)) ((q.transform _).trans e)
    · obtain ⟨w, ne⟩ := not_forall.mp avoids
      exact first_hit T hT i e s suit ne

end Journey

/-- Extract a vertical model for a smooth connected closed subscheme of an open in the base. -/
lemma vertical_connected {W : Scheme.{0}} [ConnectedSpace U]
    (f : B ⟶ Sp k) [IsQuasiProjective f] [Smooth f]
    (a : W ⟶ B) [IsOpenImmersion a]
    (i : U ⟶ W) [IsClosedImmersion i] [Smooth (i ≫ a ≫ f)] :
    Vertical f (Set.range a) (i ≫ a) := by
  obtain ⟨X, T, hT⟩ := vertical_open f a
  exact Journey.extract_run i (X.run False (i.ker.map T.j)) T hT (comap_map _ _)

end AbcDConjecture.Transcendence.Resolution
