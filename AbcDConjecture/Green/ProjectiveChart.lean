/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Topology.Neighborhoods

/-! # Affine-chart criterion for a holomorphic projective curve

Analyticity is tested in a chart containing the point. No holomorphic choice of global
homogeneous coordinates is required.
-/

@[expose] public section

open Filter
open scoped Topology

namespace AbcDConjecture.Green

variable {ι : Type*}

/-- The coordinate ratio in the chart with denominator `b`, totalized to zero off the chart. -/
noncomputable def ratio {E K : Type*} [Field K] (f : E → Projectivization K (ι → K))
    (b i : ι) (z : E) : K :=
  (f z).rep i / (f z).rep b

/-- Holomorphicity in affine projective charts: near each point a denominator stays nonzero,
and the chart coordinates are analytic at that point. -/
def IsHolomorphicCurve {K E : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] (f : E → Projectivization K (ι → K)) : Prop :=
  ∀ p, ∃ c : ι, (∀ᶠ z in 𝓝 p, (f z).rep c ≠ 0) ∧ ∀ i, AnalyticAt K (ratio f c i) p

end AbcDConjecture.Green
