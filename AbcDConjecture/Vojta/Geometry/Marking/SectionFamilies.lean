/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import AbcDConjecture.Transcendence.Geo.Proj.Ample
import AbcDConjecture.Transcendence.Geo.Proj.AmplePowers
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Transcendence.Geo.Proj.Projective
import AbcDConjecture.Vojta.Comparison.Positivity
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.Lang.CurveDegree
import AbcDConjecture.Vojta.Geometry.Marking.DetectMaps
import AbcDConjecture.Vojta.Geometry.Marking.SectionDegree
import AbcDConjecture.Vojta.Geometry.Numerical.CurveFacts
import AbcDConjecture.Vojta.KrullDimension
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Simultaneous high-degree detection of sections of a marked model

Sections whose inverse boundaries are confined to a fixed finite subset of the base have
bounded geometric degree. Consequently, a single high-degree specialization both avoids
the exceptional locus for all these sections and distinguishes every pair of them.
-/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AbcDConjecture.AlgebraicGeometry (IsProjective)

namespace AbcDConjecture.Vojta.Geometry.Lang

variable {k : Type} [Field k] [CharZero k] {C Z : Scheme.{0}} [IsIntegral C]

/-- Evaluation at any sufficiently high-degree closed point distinguishes the sections
in a boundary-controlled family and takes their values into the good open. -/
public theorem one_point_for_sections (c : C ⟶ Spec (.of k)) [GeometricallyIntegral c]
    [SmoothOfRelativeDimension 1 c] (hc : Projective c) (π : Z ⟶ C)
    [GeometricallyIntegral (π ≫ c)] (hπ : Projective π) {B : Set Z} (hB : IsClosed B)
    (props : PairFacts (π ≫ c) B) {S : Set C} (hS : S.Finite) (P : Set (C ⟶ Z))
    (hP : ∀ f ∈ P, f ≫ π = 𝟙 C ∧ f ⁻¹' B ⊆ S ∧ f ⁻¹' exceptionalLocus (π ≫ c) B ≠ Set.univ) :
    ∃ N : ℕ, ∀ {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L]
      (t : Spec (.of L) ⟶ C) [Mono t], t ≫ c = Spec.algebraMap k L → N < Module.finrank k L →
        (∀ f ∈ P, ∀ x, (t ≫ f) x ∉ exceptionalLocus (π ≫ c) B) ∧ Set.InjOn (t ≫ ·) P := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨f, hf⟩
  · exact ⟨0, by simp⟩
  have : IsProjective c := (Comparison.projective_iff c).mp hc
  have : IsProjective π := (Comparison.projective_iff π).mp hπ
  have : IsProjective (π ≫ c) := IsProjective.comp π c
  have : IsProper π := IsProjective.isProper π
  have : IsProper c := IsProjective.isProper c
  have : IsProper (π ≫ c) := IsProjective.isProper _
  have : IsIntegral Z := GeometricallyIntegral.isIntegral_of_subsingleton (π ≫ c)
  have : Nontrivial C := curve_nontrivial (Mark.dim_of_smooth_curve c)
  have lift : Function.LeftInverse π f := fun x =>
    congrArg (fun g : C ⟶ C => g x) (hP f hf).1
  have : Nontrivial Z := lift.injective.nontrivial
  have hd := (nontrivial_iff_topologicalKrullDim_pos Z).mp inferInstance
  obtain ⟨A, ha⟩ := IsProjective.exists_isVeryAmple (π ≫ c)
  have := QuasiCompact.compactSpace_of_compactSpace (π ≫ c)
  let H := Bridge.sheaf A
  have rep : Comparison.Represents A H := Comparison.represents_sheaf A
  have pos := (props.tau_valid H rep.line (rep.ample_iff.mpr ha.isAmple) hd).pos
  obtain ⟨d, hbound⟩ := Mark.uniform_section_degree c hc π hB H pos hS
  let a := Spec.algebraMap k (AlgebraicClosure k)
  let q := pullback.snd c a
  have : IsIntegral (pullback c a) := GeometricallyIntegral.isIntegral_of_subsingleton q
  have dim := Mark.dim_of_smooth_curve q
  have rules := Numerical.curveFacts q dim
  obtain ⟨N, det⟩ := one_point_of_degree_bound c rules.tensor_deg dim rules.section_deg
    (π ≫ c) props.closed ha P (fun f hf =>
      ⟨by rw [← Category.assoc, (hP f hf).1, Category.id_comp], (hP f hf).2.2⟩)
    d (fun f hf => hbound f (hP f hf).1 (hP f hf).2.1 (hP f hf).2.2)
  exact ⟨N, fun t _ ht hn => det t ht hn⟩

end AbcDConjecture.Vojta.Geometry.Lang
