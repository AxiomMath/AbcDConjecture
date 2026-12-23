/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.RingSh.SchemeModules
public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Geometry.Logarithmic.BoundaryLine
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Transcendence.Geo.Log.LogSch
import AbcDConjecture.Transcendence.Geo.ModSh.Defs
import AbcDConjecture.Transcendence.Geo.Smooth.Defs
import AbcDConjecture.Transcendence.Geo.Smooth.DimensionSmooth
import AbcDConjecture.Transcendence.LogFam.DifferentialSheaf
import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
import AbcDConjecture.Vojta.Geometry.Logarithmic.BundleProperties
import AbcDConjecture.Vojta.Geometry.Logarithmic.Cotangent
import AbcDConjecture.Vojta.Geometry.Logarithmic.JacobianScalar
import AbcDConjecture.Vojta.Geometry.Logarithmic.Reduced
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Topology.Closure
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.Sets.Closeds

/-!
# Sheaf-theoretic criteria for boundary and cotangent bundles

The normal crossings boundary line realizes the line of the reduced boundary ideal, and the
realization of the concrete cotangent module represents relative derivations. For a smooth
integral scheme over a field, its top exterior power realizes the canonical line.
-/

open _root_.AlgebraicGeometry CategoryTheory AbcDConjecture.Transcendence
open _root_.AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)
open AbcDConjecture.AlgebraicGeometry.Scheme (modFunctor relativeDx relativeDx_universal)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (rdim rdim_eq_dim)
open TopologicalSpace (Closeds)
open scoped RingSh.Realization

namespace AbcDConjecture.Vojta.Geometry.BoundaryProperties

variable {X S : Scheme.{0}}

/-- The realized relative cotangent module is a sheaf of Kähler differentials. -/
public lemma cotangent (f : X ⟶ S) :
    Vojta.IsKaehlerDifferentialSheaf f ((modFunctor X).obj (Geometry.cotangent f)) :=
  ⟨relativeDx (LogSch.unitsMap f).log, fun N ↦ relativeDx_universal (LogSch.unitsMap_strict f) N⟩

/-- A normal crossings boundary over a reduced base has reduced support and the expected
Cartier line in the category of sheaves of modules. -/
public lemma divisor_of_nc [IsReduced S] {f : X ⟶ S} {D : Set X} (h : NC f D) :
    let I := vanishingIdeal (Closeds.closure D)
    (I.support : Set X) = D ∧ IsReduced I.subscheme ∧
      Vojta.LineOf I (Bridge.sheaf (boundaryLine D)) :=
  ⟨(coe_support_boundaryIdeal D).trans h.isClosed.closure_eq,
    reduced_boundaryIdeal D, divisor h.isCartier⟩

/-- The canonical line is the top exterior power of the realized cotangent sheaf, whose local
rank is the dimension of the smooth integral scheme. -/
public lemma canonical {k : Type} [Field k] [IsIntegral X]
    (π : X ⟶ Spec (.of k)) [Smooth π] :
    ∃ n : ℕ, topologicalKrullDim X = n ∧
      Vojta.IsLocallyFreeOfRank ((modFunctor X).obj (Geometry.cotangent π)) n ∧
      Vojta.IsExteriorPower ((modFunctor X).obj (Geometry.cotangent π))
        (Bridge.sheaf (Geometry.canonical π)) n := by
  let x : X := Classical.ofNonempty
  let n := rdim π x
  have hd : topologicalKrullDim X = n := (rdim_eq_dim π x).symm
  have hr (y : X) : rdim π y = n := by exact_mod_cast (rdim_eq_dim π y).trans hd
  have h := Geometry.cotangent.vb hr
  exact ⟨n, hd, locFree h, exterior ((modFunctor X).mapIso h.detEquiv.toIso)⟩

/-- The realized canonical line satisfies Vojta's sheaf-theoretic definition. -/
public lemma isCanonical {k : Type} [Field k] [IsIntegral X]
    (π : X ⟶ Spec (.of k)) [Smooth π] :
    Vojta.Canonical π (Bridge.sheaf (Geometry.canonical π)) := by
  obtain ⟨n, _, h₁, h₂⟩ := canonical π
  exact ⟨isLine _, n, _, cotangent π, h₁, h₂⟩

end AbcDConjecture.Vojta.Geometry.BoundaryProperties
