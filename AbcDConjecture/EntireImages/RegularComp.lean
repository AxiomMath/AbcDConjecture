/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.EntireImages.LocalLift
public import AbcDConjecture.EntireImages.Regular
public import AbcDConjecture.Green.ProjectiveChart
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Order.Filter.Tendsto
import Mathlib.Topology.Constructions
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Separation.Basic

/-! # Holomorphy after a projective map with local polynomial coordinates -/

public section

open Filter
open scoped Topology

namespace AbcDConjecture.EntireImages

/-- Composing a holomorphic curve with a regular map on a containing locus preserves holomorphy. -/
theorem IsChartRegularOn.comp {K E ι κ : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedSpace K E] {f : E → Projectivization K (ι → K)}
    {g : Projectivization K (ι → K) → Projectivization K (κ → K)} {S}
    (hg : IsChartRegularOn g S) (hf : Green.IsHolomorphicCurve f) (hS : Set.range f ⊆ S) :
    Green.IsHolomorphicCurve (g ∘ f) := by
  apply isHolomorphicCurve_of_local_lifts
  intro p
  have hmem (z : E) : f z ∈ S := hS ⟨z, rfl⟩
  obtain ⟨c, U, P, hc, hU, hpU, hP⟩ := hg (f p) (hmem p)
  obtain ⟨d, hd, hratio⟩ := hf p
  have hcd : Green.ratio f d c p ≠ 0 := div_ne_zero hc hd.self_of_nhds
  have hc' : ∀ᶠ z in 𝓝 p, (f z).rep c ≠ 0 :=
    ((hratio c).continuousAt.eventually_ne hcd).mono fun _ hz ↦ (div_ne_zero_iff.mp hz).1
  let a (z : E) (i : ι) := Green.ratio f c i z
  have ha (i : ι) : AnalyticAt K (fun z ↦ a z i) p := by
    refine ((hratio i).fun_div (hratio c) hcd).congr (hd.mono ?_)
    intro z hdz
    exact div_div_div_cancel_right₀ hdz _ _
  have hcont : ContinuousAt a p := continuousAt_pi' fun i ↦ (ha i).continuousAt
  have hU' : ∀ᶠ z in 𝓝 p, a z ∈ U := hcont.tendsto.eventually_mem (hU.mem_nhds hpU)
  refine ⟨fun z j ↦ MvPolynomial.eval (a z) (P j), ?_, ?_⟩
  · intro j
    simpa only [MvPolynomial.aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial ha (P j)
  · exact (hc'.and hU').mono fun z ⟨hz, hzU⟩ ↦ hP (f z) (hmem z) hz hzU

end AbcDConjecture.EntireImages
