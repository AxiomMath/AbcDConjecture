/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Green.ProjectiveChart
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Separation.Basic

/-! # Analytic projective curves from local homogeneous lifts -/

public section

open Filter
open scoped Topology

namespace AbcDConjecture.EntireImages

/-- Analytic homogeneous coordinates may be chosen independently near each parameter. -/
theorem isHolomorphicCurve_of_local_lifts {ι K E : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedSpace K E] {f : E → Projectivization K (ι → K)}
    (h : ∀ p, ∃ v : E → ι → K, (∀ i, AnalyticAt K (fun z ↦ v z i) p) ∧
      ∀ᶠ z in 𝓝 p, ∃ hv : v z ≠ 0, f z = Projectivization.mk K (v z) hv) :
    Green.IsHolomorphicCurve f := by
  intro p
  obtain ⟨v, ha, hlift⟩ := h p
  obtain ⟨hp, _⟩ := hlift.self_of_nhds
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hp
  change v p c ≠ 0 at hc
  have hrep : ∀ᶠ z in 𝓝 p, ∃ a : Kˣ, ∀ i, (f z).rep i = (a : K) * v z i := by
    filter_upwards [hlift] with z hz
    obtain ⟨hv, hz⟩ := hz
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K (v z) hv
    rw [hz]
    exact ⟨a, fun i ↦ congrFun ha.symm i⟩
  refine ⟨c, ?_, fun i ↦ ((ha i).fun_div (ha c) hc).congr ?_⟩
  · filter_upwards [hrep, (ha c).continuousAt.eventually_ne hc] with z hz hzc
    obtain ⟨a, hcoord⟩ := hz
    rw [hcoord c]
    exact mul_ne_zero a.ne_zero hzc
  · filter_upwards [hrep] with z hz
    obtain ⟨a, hcoord⟩ := hz
    change v z i / v z c = Green.ratio f c i z
    rw [Green.ratio, hcoord i, hcoord c, mul_div_mul_left _ _ a.ne_zero]

end AbcDConjecture.EntireImages
