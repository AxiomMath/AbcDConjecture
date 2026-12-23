/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.LogDet.SchemeData
public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Vojta.Comparison.Presentation
public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
import AbcDConjecture.Geometry.LogDet.SectionFrames
import AbcDConjecture.Transcendence.Geo.TopSite.Reg
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Ring.Pi
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Iso
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sober

/-! # Generic germs in a presented frame

A regular raw unit used as a local frame computes the change from a native stalk coordinate
to the coordinate at the generic point of an integral scheme.
-/

public section

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw)
open AbcDConjecture.Transcendence (TopSite)
open AbcDConjecture.Vojta

namespace AbcDConjecture.LogDet

variable {X : Scheme.{0}} [IsIntegral X] {L : Line X} {M : X.Modules}

/-- Specializing the germ of a locally regular raw frame gives its raw generic value. -/
theorem presented_frame_generic (e : M ≅ Geometry.Bridge.sheaf L) (p : X)
    (u : (Raw X)ˣ) (hu : L.RegAt p u.val) :
    Comparison.coord e (genericPoint X)
      (genericOfStalk M p ((Comparison.coord e p).symm (u.val p))) = u.val (genericPoint X) := by
  obtain ⟨U, hp, hU⟩ := TopSite.exists_open_forall hu.eventually
  obtain ⟨s, hs⟩ := Comparison.lift_section (U := U) e (show L.RegOn U u.val from hU)
  have hp_germ : M.presheaf.germ U p hp s = (Comparison.coord e p).symm (u.val p) := by
    apply (Comparison.coord e p).injective
    rw [LinearEquiv.apply_symm_apply, Comparison.raw_coord]
    exact hs p hp
  have hη := (genericPoint_specializes p).mem_open U.isOpen hp
  rw [← hp_germ, genericOfStalk,
    M.presheaf.germ_stalkSpecializes_apply hp (genericPoint_specializes p), Comparison.raw_coord]
  exact hs _ hη

/-- The stalk and generic coordinates of any germ, compared using a locally regular raw
frame. This form does not require division. -/
theorem presented_frame_scale (e : M ≅ Geometry.Bridge.sheaf L) (p : X)
    (u : (Raw X)ˣ) (hu : L.RegAt p u.val) (v : M.presheaf.stalk p) :
    Comparison.coord e (genericPoint X) (genericOfStalk M p v) *
        algebraMap (X.presheaf.stalk p) X.functionField (u.val p) =
      algebraMap (X.presheaf.stalk p) X.functionField (Comparison.coord e p v) *
        u.val (genericPoint X) := by
  have hcoord (z : M.presheaf.stalk p) :
      Comparison.coord e (genericPoint X) (genericOfStalk M p z) =
        algebraMap (X.presheaf.stalk p) X.functionField (Comparison.coord e p z) *
          Comparison.coord e (genericPoint X)
            (genericOfStalk M p ((Comparison.coord e p).symm 1)) := by
    simpa only [map_smul, smul_eq_mul] using
      congrArg (Comparison.coord e (genericPoint X)) (generic_frame_smul p (Comparison.coord e p) z)
  have hframe := hcoord ((Comparison.coord e p).symm (u.val p))
  rw [LinearEquiv.apply_symm_apply, presented_frame_generic e p u hu] at hframe
  rw [hcoord v, hframe, mul_right_comm, mul_assoc]

/-- The generic coordinate of the stalk vector with coordinate one is the ratio of the
raw frame's generic value to its stalk value in the function field. -/
theorem presented_frame_ratio (e : M ≅ Geometry.Bridge.sheaf L) (p : X)
    (u : (Raw X)ˣ) (hu : L.RegAt p u.val) :
    Comparison.coord e (genericPoint X) (genericOfStalk M p ((Comparison.coord e p).symm 1)) =
      u.val (genericPoint X) / algebraMap (X.presheaf.stalk p) X.functionField (u.val p) := by
  have hp : IsUnit (u.val p) :=
    u.isUnit.map (Pi.evalRingHom (fun x : X => (X.presheaf.stalk x : Type)) p)
  apply ((hp.map (algebraMap (X.presheaf.stalk p) X.functionField)).eq_div_iff).2
  simpa only [LinearEquiv.apply_symm_apply, map_one, one_mul] using
    presented_frame_scale e p u hu ((Comparison.coord e p).symm 1)

end AbcDConjecture.LogDet
