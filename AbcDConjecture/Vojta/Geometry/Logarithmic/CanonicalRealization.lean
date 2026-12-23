/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Vojta.Geometry.LineBundle.InvertibleSheaves
import AbcDConjecture.Vojta.Geometry.Logarithmic.BundleCriterion
import AbcDConjecture.Vojta.Geometry.Logarithmic.ParameterCharts
import AbcDConjecture.Vojta.Geometry.Logarithmic.Reduced

/-!
# The realized log canonical bundle

The top exterior power of the Kähler differentials in framed coordinates realizes the canonical
bundle. Tensoring with the Cartier line realizes the log canonical bundle. On a smooth scheme over
a perfect field, a literal crossing ideal agrees stalkwise with the reduced ideal.
-/

public noncomputable section

open AbcDConjecture _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData (ext_stalk)
open _root_.AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

namespace AbcDConjecture.Vojta.Geometry

variable {X : Scheme.{0}} {k : Type} [Field k] (π : X ⟶ Spec (.of k))

/-- The canonical line tensored with the line of a reduced NC boundary is log canonical. -/
theorem logCanonical_realization [Smooth π] [IsIntegral X] {D : Set X} (h : NC π D) :
    Vojta.IsLogCanonicalBundle π (vanishingIdeal (Closeds.closure D))
      (Bridge.sheaf (logCanonical π D)) :=
  ⟨_, _, BoundaryProperties.isCanonical π, (BoundaryProperties.divisor_of_nc h).2.2,
    Line.realize_tensor ..⟩

/-- A stalkwise product of regular parameters gives the reduced ideal of the boundary and its
associated log canonical sheaf. -/
theorem logCanonical_realization_of_crossing [PerfectField k] [Smooth π] [IsIntegral X]
    {I : X.IdealSheafData} (h : Vojta.HasSimpleNormalCrossings I) :
    Vojta.IsLogCanonicalBundle π I (Bridge.sheaf (logCanonical π I.support)) := by
  have e : I = vanishingIdeal (Closeds.closure (I.support : Set X)) :=
    ext_stalk fun x => crossing_stalk_eq_reduced (I := I) (x := x) π (h x)
  have hNC : NC π I.support := by
    intro x
    obtain ⟨Y, p, _, hx, hs, _⟩ := exists_open_snc_of_crossing (I := I) (x := x) π (h x)
    exact ⟨Y, p, inferInstance, hx, hs⟩
  exact (congrArg (fun J => Vojta.IsLogCanonicalBundle π J
    (Bridge.sheaf (logCanonical π I.support))) e).mpr (logCanonical_realization π hNC)

end AbcDConjecture.Vojta.Geometry
