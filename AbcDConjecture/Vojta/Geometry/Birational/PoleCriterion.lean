/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.LineBundle.RationalSections
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import AbcDConjecture.Transcendence.Geo.Log.Pole
import AbcDConjecture.Transcendence.Geo.ModSh.Top
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Proj.TwistQC
import AbcDConjecture.Vojta.Geometry.Birational.Hartogs
import AbcDConjecture.Vojta.Geometry.LineBundle.SectionOperations
import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.Inseparable

/-!
# Pole criterion for rational sections of line bundles

On a smooth integral scheme over a field, a rational section is regular
if it is regular at every stalk that is a discrete valuation ring.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry (Sp)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line atGen_apply)

variable {X : Scheme.{0}} [IsIntegral X] {L : Line X} {x : X} {f : X.functionField}

namespace AbcDConjecture.Transcendence.LineBundle

private lemma regular_iff_range_genericGen :
    L.Regular x f ↔ f ∈ Set.range ((genericGen x).actMod L.toMod) := by
  rw [regular_iff]
  constructor
  · rintro ⟨s, h, rfl⟩
    exact ⟨s x, (genericGen x).actMod_regAt (M := L.toMod) h⟩
  · rintro ⟨a, ha⟩
    obtain ⟨s, h, rfl⟩ := L.toMod.exists_regAt a
    exact ⟨s, h, ((genericGen x).actMod_regAt h).symm.trans ha⟩

/-- A rational section is regular at a normal Noetherian stalk if it is regular at all
DVR stalks generizing it. -/
lemma Regular.of_dvr [IsNoetherianRing (X.presheaf.stalk x)]
    [IsIntegrallyClosed (X.presheaf.stalk x)]
    (h : ∀ y, y ⤳ x → IsDiscreteValuationRing (X.presheaf.stalk y) → L.Regular y f) :
    L.Regular x f := by
  obtain ⟨ι, -, hv⟩ := L.vb x
  exact regular_iff_range_genericGen.mpr (hv.generic_of_dvr f fun y hy hd ↦
    regular_iff_range_genericGen.mp (h y hy hd))

end AbcDConjecture.Transcendence.LineBundle

namespace AbcDConjecture.Vojta.Geometry

/-- Effectivity is equivalent to a nonzero rational section with no poles at DVR stalks. -/
lemma eff_iff_dvr {k : Type} [Field k] (π : X ⟶ Sp k) [Smooth π] :
    Eff L ↔ ∃ f : X.functionField, f ≠ 0 ∧
      ∀ x, IsDiscreteValuationRing (X.presheaf.stalk x) → L.Regular x f := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  rw [eff_iff_regular]
  refine exists_congr fun f ↦ and_congr_right' ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  have := normal_of_smooth π x
  exact .of_dvr fun y _ ↦ h y

end AbcDConjecture.Vojta.Geometry
