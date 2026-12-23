/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
public import AbcDConjecture.Vojta.Geometry.Numerical.ThresholdBounds
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Vojta.Comparison.Positivity
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.Numerical.GeometricSamples
import AbcDConjecture.Vojta.Geometry.Numerical.ThresholdPositivity
import AbcDConjecture.Vojta.Geometry.Numerical.UniformEffectivity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The geometric slope threshold of a log-general pair

Over an algebraically closed field the dense-open divisor bound gives a single positive rational
slope on every tested resolution. Smaller rational slopes are realized by section ratios. The
geometric threshold is positive and its local suprema are independent of the resolutions.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.Vojta.Geometry.Numerical

open Comparison
open AbcDConjecture.AlgebraicGeometry (IsProjective)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} {π : X ⟶ Spec (.of k)}
    {D : Set X} {H : X.Modules}

/-- Over an algebraically closed field, the positive infimum in the definition of the
threshold is a genuine bound, and the supremum on each tested subvariety is independent
of the chosen resolution. -/
public theorem infSupFacts [IsAlgClosed k] [IsIntegral X] (hp : Projective π)
    (hD : IsClosed D) (hne : D ≠ Set.univ) (hg : GeneralType π D)
    (hH : IsLine H) (ha : Ample H) (hdim : 0 < topologicalKrullDim X) :
    InfSupFacts π D H (sInf (sSup '' samples π D H)) := by
  obtain ⟨A, hA⟩ := isLine_iff_exists_representation.mp hH
  obtain ⟨hproper, n, hn, hu⟩ := uniform_tested_qEff hp hD hne hg hA ha
  exact infSupFacts_of_uniform_qEff hp hD hA ha hdim hg hproper hn hu

/-- A rational slope below a tested supremum yields an actual effective divisor after
clearing denominators. The exponent from the uniform divisor bound is not an assumption. -/
public theorem sectionRatio_on_test [IsAlgClosed k] [IsIntegral X] (hp : Projective π)
    (hD : IsClosed D) (hne : D ≠ Set.univ) (hg : GeneralType π D) (hH : IsLine H) (ha : Ample H)
    {Y V : Scheme.{0}} {i : Y ⟶ X} (hi : Tested π D i) {f : V ⟶ Y}
    (hf : Resolution (i ≫ π) (i ⁻¹' D) f) {a b : ℕ} (hb : 0 < b)
    (ht : (a : ℝ) / b < sSup (slopes (logK (i ≫ π) (i ⁻¹' D) f)
      ((Scheme.Modules.pullback (f ≫ i)).obj H))) :
    SectionRatio (logK (i ≫ π) (i ⁻¹' D) f) ((Scheme.Modules.pullback (f ≫ i)).obj H) a b := by
  obtain ⟨A, hA⟩ := isLine_iff_exists_representation.mp hH
  obtain ⟨_, _, hn, hu⟩ := uniform_tested_qEff hp hD hne hg hA ha
  exact sectionRatio_of_lt_resolved_threshold hp hD hA ha hi hf hn (hu i hi f hf) hb ht

/-- All four threshold properties in `PairFacts.tau_valid`, for the native geometric
threshold obtained by scalar extension to the algebraic closure. -/
public theorem tau_valid [GeometricallyIntegral π] (hp : Projective π)
    (hD : IsClosed D) (hne : D ≠ Set.univ) (hpair : Pair π D) (hH : IsLine H) (ha : Ample H)
    (hdim : 0 < topologicalKrullDim X) :
    let a := Spec.algebraMap k (AlgebraicClosure k)
    let p := pullback.fst π a
    InfSupFacts (pullback.snd π a) (p ⁻¹' D) ((Scheme.Modules.pullback p).obj H)
      (slopeThreshold π D H) := by
  intro a p
  obtain ⟨hI, hπ, hd, hB, hneB, hg, A, hA, hample⟩ :=
    geometric_sample_data hp hD hne hpair hH ha hdim
  have := (projective_iff _).mp hπ
  have := IsProjective.isProper (pullback.snd π a)
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd π a)
  exact infSupFacts hπ hB hneB hg hA.line (hA.ample_iff.mpr hample) hd

end AbcDConjecture.Vojta.Geometry.Numerical
