/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Comparison.Presentation
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Statements
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Vojta.Comparison.Positivity
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionComparison
import AbcDConjecture.Vojta.Geometry.Exceptional.Comparison
import AbcDConjecture.Vojta.Geometry.Exceptional.Valid
import AbcDConjecture.Vojta.Geometry.Numerical.ResolvedSamples
import AbcDConjecture.Vojta.Geometry.Scheme.GeometricIntegrality

/-!
# A single positive rational slope for every sample

A single positive effective rational slope works on the composite from each resolution of a tested
subvariety. Its reference line is big and the geometric exceptional locus agrees with the
exceptional union.
-/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta.Geometry.Numerical

open AbcDConjecture.AlgebraicGeometry (IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap)
open Comparison

/-- On a projective pair of log general type, the exceptional union is proper and every
resolved test admits the same cleared denominator for the positive slope `1 / n`. -/
public theorem uniform_tested_qEff {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Spec (.of k)} (hp : Projective π)
    {D : Set X} (hD : IsClosed D) (hne : D ≠ Set.univ) (hg : GeneralType π D)
    {A : Line X} {H : X.Modules} (hA : Represents A H) (ha : Ample H) :
    exceptionalUnion π D ≠ Set.univ ∧ ∃ n : ℕ, 0 < n ∧
      ∀ {Y : Scheme.{0}} (i : Y ⟶ X), Tested π D i →
        ∀ {V : Scheme.{0}} (f : V ⟶ Y), Resolution (i ≫ π) (i ⁻¹' D) f →
          QEff (logCanonical (f ≫ i ≫ π) (f ⁻¹' i ⁻¹' D) ^ n / lineMap (f ≫ i) A) := by
  have := (projective_iff π).mp hp
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := geom_integral_of_closed π
  have facts := exceptional_valid π hD hne
  have he := facts.props (facts.geom_iff.mpr ((generalType_iff π hD).mp hg))
  have eq := (exceptionalUnion_eq π hD).trans he.eq_badUnion.symm
  obtain ⟨n, hn, hbound⟩ := he.slope (hA.ample_iff.mp ha)
  refine ⟨eq ▸ he.ne_univ, n, hn, ?_⟩
  intro Y i hi V f hf
  have := hf.1
  have hh := (resolution_iff (hD.preimage i.continuous)).mp hf
  obtain ⟨hb, hnt, hgood⟩ := resolved_test hp hi hf hA ha
  have : IsProjective ((f ≫ i) ≫ π) := by simpa only [Category.assoc] using hh.projective
  have := geom_integral_of_closed ((f ≫ i) ≫ π)
  have hc : SNC ((f ≫ i) ≫ π) ((f ≫ i) ⁻¹' D) := by
    rw [Category.assoc]
    exact hh.snc
  simpa only [Category.assoc, show (f ≫ i) ⁻¹' D = f ⁻¹' i ⁻¹' D from rfl]
    using hbound (f ≫ i) hc hb (eq ▸ hgood)

end AbcDConjecture.Vojta.Geometry.Numerical
