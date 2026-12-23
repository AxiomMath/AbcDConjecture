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
public import AbcDConjecture.Vojta.Geometry.Numerical.ThresholdBounds
public import AbcDConjecture.Vojta.Statements
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Vojta.Comparison.LogCanonical
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
import AbcDConjecture.Vojta.Geometry.Numerical.EffectiveSlopes
import AbcDConjecture.Vojta.Geometry.Numerical.RationalEffectivity
import AbcDConjecture.Vojta.Geometry.Numerical.ResolutionEffectivity
import AbcDConjecture.Vojta.Geometry.Numerical.ResolvedSamples
import AbcDConjecture.Vojta.Geometry.Numerical.SectionRatio
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# The slope threshold over an algebraically closed field

A uniform effective rational slope on the tested resolutions gives a strictly positive lower
bound. Effectivity below each local supremum and its invariance under change of resolution
then give equality of the local suprema on any two resolutions of the same subvariety.
-/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry (IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap comp_lineMap)

namespace AbcDConjecture.Vojta.Geometry.Numerical

open Comparison

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Scheme.{0}} {π : X ⟶ Spec (.of k)} {D : Set X} {H : X.Modules} {A : Line X}

/-- On a tested resolution, a uniform effective rational slope bounds the slope supremum from below
and gives rational effectivity at every smaller nonnegative rational slope. -/
private theorem resolved_threshold (hp : Projective π) (hD : IsClosed D)
    (hA : Represents A H) (ha : Ample H) {Y V : Scheme.{0}} {i : Y ⟶ X} (hi : Tested π D i)
    {f : V ⟶ Y} (hf : Resolution (i ≫ π) (i ⁻¹' D) f) {n : ℕ} (hn : 0 < n)
    (hq : QEff (logCanonical (f ≫ i ≫ π) (f ⁻¹' i ⁻¹' D) ^ n / lineMap (f ≫ i) A)) :
    let S := slopes (logK (i ≫ π) (i ⁻¹' D) f) ((Scheme.Modules.pullback (f ≫ i)).obj H)
    (1 : ℝ) / n ≤ sSup S ∧ IsLUB S (sSup S) ∧
      ∀ a b : ℕ, 0 < b → (a : ℝ) / b < sSup S →
        QEff (logCanonical (f ≫ i ≫ π) (f ⁻¹' i ⁻¹' D) ^ b / (lineMap (f ≫ i) A) ^ a) := by
  dsimp only
  rw [resolved_slopes hD hf hA]
  obtain ⟨hbig, hnt, _⟩ := resolved_test hp hi hf hA ha
  have := hf.1
  have := hf.2.1
  have := (projective_iff _).mp hf.2.2.1
  have hq' : QEff (logCanonical (f ≫ i ≫ π) (f ⁻¹' i ⁻¹' D) ^ n /
      (lineMap (f ≫ i) A) ^ (1 : ℕ)) := by simpa only [pow_one] using hq
  obtain ⟨hlub, heff⟩ := goodThreshold (f ≫ i ≫ π) hbig hn hq'
  exact ⟨by simpa only [Nat.cast_one] using le_threshold (f ≫ i ≫ π) hlub hn hq', hlub, heff⟩

/-- A nonnegative rational strictly below the local slope supremum on a tested resolution
has a native section witness. In particular this applies to ratios below the infimum of the
sample suprema. -/
public theorem sectionRatio_of_lt_resolved_threshold (hp : Projective π) (hD : IsClosed D)
    (hA : Represents A H) (ha : Ample H) {Y V : Scheme.{0}} {i : Y ⟶ X} (hi : Tested π D i)
    {f : V ⟶ Y} (hf : Resolution (i ≫ π) (i ⁻¹' D) f) {n : ℕ} (hn : 0 < n)
    (hq : QEff (logCanonical (f ≫ i ≫ π) (f ⁻¹' i ⁻¹' D) ^ n / lineMap (f ≫ i) A))
    {a b : ℕ} (hb : 0 < b) (ht : (a : ℝ) / b <
      sSup (slopes (logK (i ≫ π) (i ⁻¹' D) f) ((Scheme.Modules.pullback (f ≫ i)).obj H))) :
    SectionRatio (logK (i ≫ π) (i ⁻¹' D) f) ((Scheme.Modules.pullback (f ≫ i)).obj H) a b := by
  have := hf.1
  exact (sectionRatio_iff_qEff (represents_logK (hD.preimage i.continuous) hf)
    (hA.pull (f ≫ i))).mpr ((resolved_threshold hp hD hA ha hi hf hn hq).2.2 a b hb ht)

/-- Over an algebraically closed field of characteristic zero, a uniform rationally effective
slope `1/n` on every tested resolution gives a genuine positive threshold with resolution-
independent local suprema. -/
public theorem infSupFacts_of_uniform_qEff [IsIntegral X] (hp : Projective π) (hD : IsClosed D)
    (hA : Represents A H) (ha : Ample H) (hdim : 0 < topologicalKrullDim X)
    (h : GeneralType π D) (hproper : exceptionalUnion π D ≠ Set.univ) {n : ℕ} (hn : 0 < n)
    (hunif : ∀ {Y : Scheme.{0}} (i : Y ⟶ X), Tested π D i →
      ∀ {V : Scheme.{0}} (f : V ⟶ Y), Resolution (i ≫ π) (i ⁻¹' D) f →
        QEff (logCanonical (f ≫ i ≫ π) (f ⁻¹' i ⁻¹' D) ^ n / lineMap (f ≫ i) A)) :
    InfSupFacts π D H (sInf (sSup '' samples π D H)) := by
  have hne : (samples π D H).Nonempty := samples_nonempty_of_generalType hdim hproper h
  have hS : ∀ S ∈ samples π D H, (1 : ℝ) / n ≤ sSup S ∧ IsLUB S (sSup S) := by
    rintro S ⟨Y, i, hi, V, f, hf, rfl⟩
    obtain ⟨hbound, hlub, _⟩ := resolved_threshold hp hD hA ha hi hf hn (hunif i hi f hf)
    exact ⟨hbound, hlub⟩
  have hlow : (1 : ℝ) / n ∈ lowerBounds (sSup '' samples π D H) := by
    rintro _ ⟨S, hmem, rfl⟩
    exact (hS S hmem).1
  have hpos : 0 < (1 : ℝ) / n := div_pos one_pos (Nat.cast_pos.mpr hn)
  have hglb := isGLB_csInf (hne.image sSup) ⟨_, hlow⟩
  refine ⟨hpos.trans_le (hglb.2 hlow), hglb, fun S hmem => (hS S hmem).2, ?_⟩
  intro Y i hi V W f hf g hg
  have := (projective_iff π).mp hp
  have := IsProjective.isProper π
  have := hi.1.2.1
  have : IsSeparated (i ≫ π) := inferInstance
  have compare {V₁ V₂ : Scheme.{0}} (f₁ : V₁ ⟶ Y) (f₂ : V₂ ⟶ Y)
      (hf₁ : Resolution (i ≫ π) (i ⁻¹' D) f₁) (hf₂ : Resolution (i ≫ π) (i ⁻¹' D) f₂) :
      sSup (slopes (logK (i ≫ π) (i ⁻¹' D) f₁) ((Scheme.Modules.pullback (f₁ ≫ i)).obj H)) ≤
        sSup (slopes (logK (i ≫ π) (i ⁻¹' D) f₂) ((Scheme.Modules.pullback (f₂ ≫ i)).obj H)) := by
    by_contra! hlt
    have h₁ := resolved_threshold hp hD hA ha hi hf₁ hn (hunif i hi f₁ hf₁)
    have h₂ := resolved_threshold hp hD hA ha hi hf₂ hn (hunif i hi f₂ hf₂)
    obtain ⟨a, b, hb, hsec, hlt', _⟩ := exists_sectionRatio_between hlt (hpos.trans_le h₁.1)
      (fun _ _ hb ht => sectionRatio_of_lt_resolved_threshold hp hD hA ha hi hf₁ hn
        (hunif i hi f₁ hf₁) hb ht)
    have := hf₁.1
    have hq₁ := (sectionRatio_iff_qEff (represents_logK (hD.preimage i.continuous) hf₁)
      (hA.pull (f₁ ≫ i))).mp hsec
    have htrans := qEff_resolution_iff_resolution (hD.preimage i.continuous) hf₁ hf₂
      (lineMap i A) a b
    simp only [comp_lineMap, MonoidHom.comp_apply] at hq₁
    have hq₂ : QEff (logCanonical (f₂ ≫ i ≫ π) (f₂ ⁻¹' i ⁻¹' D) ^ b /
        (lineMap (f₂ ≫ i) A) ^ a) := by
      simpa only [comp_lineMap, MonoidHom.comp_apply] using htrans.mp hq₁
    have := hf₂.1
    have := (projective_iff _).mp hf₂.2.2.1
    have hm := mem_slopes (f₂ ≫ i ≫ π) hb hq₂
    rw [← resolved_slopes hD hf₂ hA] at hm
    exact hlt'.not_ge (h₂.2.1.1 hm)
  exact le_antisymm (compare f g hf hg) (compare g f hg hf)

end AbcDConjecture.Vojta.Geometry.Numerical
