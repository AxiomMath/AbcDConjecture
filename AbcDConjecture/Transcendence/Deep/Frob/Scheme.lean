/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Deep.Frob.LiftChart
public import AbcDConjecture.Transcendence.Geo.Log.LogSch
public import AbcDConjecture.Transcendence.Geo.Smooth.Defs
import AbcDConjecture.Transcendence.Geo.Smooth.Basic
import AbcDConjecture.Transcendence.Geo.Smooth.NilLift
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Infinitesimal coordinates on log schemes

A full chart on a scheme lifts over nil thickenings. Over a trivial base log
structure, a free chart then identifies which coordinates should be treated
as logarithmic.
-/

public section

namespace AbcDConjecture

open AbcDConjecture _root_.AlgebraicGeometry CategoryTheory

universe u w

namespace AlgebraicGeometry.Scheme.Hom

/-- A chart gives coordinates for lifting along surjections with nil kernel on stalks. -/
lemma Chart.nilCoord
    {X Y : Scheme.{u}} {f : X ⟶ Y} {x : X} {ι : Type*}
    [Finite ι] {z : ι → X.presheaf.stalk x} (h : f.Chart x z) :
    RingHom.NilCoord.{w} (f.stalkMap x).hom z where
  lift hs hn := h.coord.lift_mapOs_nil hs (fun a ha => mem_nilradical.mpr (hn a ha))
  ext _ hn := h.ext_mapOs_nil (fun a ha => mem_nilradical.mpr (hn a ha))

end AlgebraicGeometry.Scheme.Hom

namespace Transcendence.LogSch.Hom

variable {S T : LogSch} {f : S ⟶ T} {x : S.X}
variable {ι κ : Type*} [Finite ι] [Finite κ]

/-- Over a trivial base log structure, a free chart in ordinary coordinates gives
log infinitesimal coordinates on the stalk. -/
lemma isCoord_free (ht : T.TrivialAt (f.hom x)) {z : ι → S.M x}
    {y : κ → S.X.presheaf.stalk x} (hz : (S.log.stalk x).IsFreeChart z)
    (hc : f.hom.Chart x (Sum.elim (S.α x ∘ z) y)) :
    PLRing.Hom.IsCoord.{0} (f.pl.stalk x) ((S.PL.stalk x).logTerms z y) :=
  .of_free ht hz hc.nilCoord

end Transcendence.LogSch.Hom
end AbcDConjecture
