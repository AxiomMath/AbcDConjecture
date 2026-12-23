/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Comparison.Presentation
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Vojta.Comparison.LogCanonical
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.OpenHeight.ThresholdValidity
import AbcDConjecture.Vojta.Geometry.Numerical.SectionRatio
import AbcDConjecture.Vojta.Geometry.OpenHeight.Bound
import AbcDConjecture.Vojta.Geometry.OpenHeight.FromTruncated
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A uniform effective margin on the source resolutions

The sheaf slope threshold supplies one rational coefficient above the desired real
coefficient. Log general type supplies an initial effective ratio on the geometric tests,
and the numerical separation theorem supplies genuine rational effectivity at the chosen
coefficient. The same exponents then work on every source resolution by component and
field descent.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap)

namespace AbcDConjecture.Vojta.Geometry.OpenHeight

/-- The threshold of the ample reference sheaf supplies positive exponents `a, b` such
that `a / b` is strictly between `c` and the threshold, and the corresponding twist is
rationally effective on every source test resolution. -/
public theorem exists_uniform_qEff_margin {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Spec (.of K)) [GeometricallyIntegral π]
    (hp : Projective π) (hdim : 0 < topologicalKrullDim X) {D : Set X} (hD : IsClosed D)
    (hne : D ≠ Set.univ) (hPair : Pair π D) {H : X.Modules} {A : Line X}
    (hA : Comparison.Represents A H) (ha : Ample H) {c : ℝ} (hc : 0 < c)
    (hct : c < slopeThreshold π D H) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ c < (a : ℝ) / b ∧ (a : ℝ) / b < slopeThreshold π D H ∧
      ∀ {Y V : Scheme.{0}} [Nontrivial Y] (i : Y ⟶ X) [IsClosedImmersion i],
        i ⁻¹' exceptionalLocus π D ≠ Set.univ →
        ∀ f : V ⟶ Y, Resolution (i ≫ π) (i ⁻¹' D) f →
          QEff (logCanonical ((f ≫ i) ≫ π) ((f ≫ i) ⁻¹' D) ^ b / lineMap (f ≫ i) A ^ a) := by
  obtain ⟨a, b, hb, hca, hat, _⟩ := exists_uniform_slope_margin π D H hc hct
  have ha₀ : 0 < a := Nat.pos_of_ne_zero fun e ↦
    hc.not_gt (by simpa only [e, Nat.cast_zero, zero_div] using hca)
  let e := Spec.algebraMap K (AlgebraicClosure K)
  let p := pullback.fst π e
  let π' := pullback.snd π e
  have := (Comparison.projective_iff π).mp hp
  have : IsProper π := AbcDConjecture.AlgebraicGeometry.IsProjective.isProper π
  have hrep := hA.pull p
  obtain ⟨htau, heff⟩ := thresholds_valid π hp hD hne hPair hA.line ha hdim
  refine ⟨a, b, ha₀, hb, hca, hat, ?_⟩
  intro Y V _ i _ hi f hf
  refine qEff_resolution_of_geometric π hD A a b i hi hf ?_
  dsimp only
  intro Z W j hj r hr
  let S := slopes (logK (j ≫ π') (j ⁻¹' (p ⁻¹' D)) r)
    ((Scheme.Modules.pullback (r ≫ j)).obj ((Scheme.Modules.pullback p).obj H))
  have hS : S ∈ samples π' (p ⁻¹' D) ((Scheme.Modules.pullback p).obj H) :=
    ⟨Z, j, hj, W, r, hr, rfl⟩
  have hlt : (a : ℝ) / b < sSup S := hat.trans_le (htau.genuine_inf.1 ⟨S, hS, rfl⟩)
  have hsec := heff j hj r hr hb hlt
  have := hr.1
  exact (Numerical.sectionRatio_iff_qEff (Comparison.represents_logK
    ((hD.preimage p.continuous).preimage j.continuous) hr)
    (hrep.pull (r ≫ j))).mp hsec

end AbcDConjecture.Vojta.Geometry.OpenHeight
