/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

import AbcDConjecture.Geometry.OpenCoverDimension
public import AbcDConjecture.Geometry.Plane.Smooth.Cover
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.KrullDimension
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Order.KrullDimension
import Mathlib.Order.RelSeries
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Sober

/-! # Krull dimension from the signed surface's affine charts -/

public section

open AlgebraicGeometry CategoryTheory Order

namespace AbcDConjecture.Plane

/-- The scheme dimension is two if each affine coordinate ring has dimension two. -/
theorem signedSurface_dimension_of_charts {K : Type} [Field K] {n : ℕ} {a : Fin 4 → Kˣ}
    (charts : ∀ i, ChartPresentation n a i)
    (h : ∀ i, ringKrullDim (SurfaceChartRing n a i) = 2) :
    topologicalKrullDim (signedSurface n a) = 2 := by
  let U := signedSurfaceChartCover charts
  have hU (i : U.I₀) : topologicalKrullDim (U.X i) = 2 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans (h i)
  apply le_antisymm
  · exact topologicalKrullDim_le_of_openCover U 2 (fun i ↦ (hU i).le)
  · let i : U.I₀ := (0 : Fin 4)
    exact (hU i).ge.trans (U.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le

end AbcDConjecture.Plane
