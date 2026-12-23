/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Numerical.ThresholdBounds
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Vojta.Comparison.Positivity
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.Numerical.GeometricSamples
import AbcDConjecture.Vojta.Geometry.Numerical.GeometricThreshold
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Validity of the geometric threshold

The geometric slope threshold is positive and the local suprema are independent of resolutions.
Every nonnegative rational slope strictly below a sampled supremum gives an effective Cartier
difference after clearing denominators, on the same algebraic-closure base change with the pullback
of the reference sheaf.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.Vojta.Geometry

/-- The geometric threshold is positive, its infimum and local suprema are genuine, and every
strictly smaller rational slope on a test resolution has a Cartier section witness. -/
public theorem thresholds_valid {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    (π : X ⟶ Spec (.of k)) [GeometricallyIntegral π] (hp : Projective π)
    {D : Set X} (hD : IsClosed D) (hne : D ≠ Set.univ) (hpair : Pair π D)
    {H : X.Modules} (hH : IsLine H) (ha : Ample H) (hdim : 0 < topologicalKrullDim X) :
    let e := Spec.algebraMap k (AlgebraicClosure k)
    let p := pullback.fst π e
    let π' := pullback.snd π e
    let D' := p ⁻¹' D
    let H' := (Scheme.Modules.pullback p).obj H
    InfSupFacts π' D' H' (slopeThreshold π D H) ∧
      ∀ {Z W : Scheme.{0}} (j : Z ⟶ pullback π e), Tested π' D' j →
        ∀ f : W ⟶ Z, Resolution (j ≫ π') (j ⁻¹' D') f →
          let L := logK (j ≫ π') (j ⁻¹' D') f
          let A := (Scheme.Modules.pullback (f ≫ j)).obj H'
          ∀ {a b : ℕ}, 0 < b → (a : ℝ) / b < sSup (slopes L A) →
            Numerical.SectionRatio L A a b := by
  intro e p π' D' H'
  refine ⟨Numerical.tau_valid hp hD hne hpair hH ha hdim, ?_⟩
  obtain ⟨_, hp', _, hD', hne', hg', A, hA, hample⟩ :=
    Numerical.geometric_sample_data hp hD hne hpair hH ha hdim
  have := (Comparison.projective_iff π').mp hp'
  have := AbcDConjecture.AlgebraicGeometry.IsProjective.isProper π'
  have := QuasiCompact.compactSpace_of_compactSpace π'
  intro Z W j hj f hf L A' a b hb hs
  exact Numerical.sectionRatio_on_test hp' hD' hne' hg' hA.line (hA.ample_iff.mpr hample)
    hj hf hb hs

end AbcDConjecture.Vojta.Geometry
