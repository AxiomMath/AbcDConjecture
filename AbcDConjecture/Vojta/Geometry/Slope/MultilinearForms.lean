/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Slope.AdelicMetric

/-!
# The slope inequality applied to multilinear forms

For a nonzero multilinear form on a family of adelic metric spaces, the integral of a logarithmic
norm majorant is at least the sum of lower bounds for the minimal quotient slopes.
-/

@[expose] public section

open MeasureTheory

namespace AbcDConjecture.Vojta.Geometry

def SlopeInequality : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {V : Type} [MeasurableSpace V]
    {G : GloballyValuedField K V} {ι : Type} [Fintype ι]
    {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [∀ i, FiniteDimensional K (E i)]
    (m : ∀ i, AdelicMetric G (E i)), (∀ i, (m i).Good) →
  ∀ (r : ι → ℝ), (∀ i, (m i).MinGE (r i)) →
  ∀ (t : MultilinearMap K E K), t ≠ 0 →
  ∀ (g : V → ℝ), Integrable g G.μ →
  (∀ᵐ v ∂G.μ, ∀ x, G.abs v (t x) ≤ Real.exp (g v) * ∏ i, m i v (x i)) →
  ∑ i, r i ≤ ∫ v, g v ∂G.μ

end AbcDConjecture.Vojta.Geometry
