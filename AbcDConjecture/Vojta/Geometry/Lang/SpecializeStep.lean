/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Lang.FinitenessCriterion
public import AbcDConjecture.Vojta.Geometry.Lang.Induction
public import AbcDConjecture.Vojta.Geometry.Lang.Nondensity
public import AbcDConjecture.Vojta.Geometry.Marking.GenericInclusions
public import AbcDConjecture.Vojta.Geometry.Marking.TotalSpace
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.EssentialFiniteness
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Proj.Projective
import AbcDConjecture.Transcendence.PeriodRelations.GoodCurve.Extension
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Lang.AdmissibleSets
import AbcDConjecture.Vojta.Geometry.Lang.CurveDegree
import AbcDConjecture.Vojta.Geometry.Lang.HighDegreePoints
import AbcDConjecture.Vojta.Geometry.Lang.Specialization
import AbcDConjecture.Vojta.Geometry.Marking.ProjectiveCurveModel
import AbcDConjecture.Vojta.Geometry.Marking.SectionDegree
import AbcDConjecture.Vojta.Geometry.Marking.SectionFamilies
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.Closure
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.Sober

/-! # Specialization to a curve for Lang finiteness

Extend points of the generic fibre to sections, then specialize on the common open supplied by
`control`. At a sufficiently high-degree closed point, evaluation avoids the exceptional locus
and distinguishes the sections; finiteness in that fibre then gives generic finiteness.
-/

open _root_.AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry (IsProjective)

namespace AbcDConjecture.Vojta.Geometry.Lang

variable {k K : Type} [Field k] [Field K] {C Z X : Scheme.{0}} [IsIntegral C]
  {c : C ⟶ Spec (.of k)} [SmoothOfRelativeDimension 1 c] {π : Z ⟶ C} {η : Spec (.of K) ⟶ C}

/-- A point of the generic fibre of a projective morphism over a smooth projective curve
extends to a section over the whole curve. -/
public lemma section_extend (hc : Projective c) (hπ : Projective π) (hη : IsGenericInclusion η)
    (x : Spec (.of K) ⟶ Z) (e : x ≫ π = η) :
    ∃ f : C ⟶ Z, η ≫ f = x ∧ f ≫ π = 𝟙 C := by
  have : IsProjective c := (Comparison.projective_iff c).mp hc
  have : IsProjective π := (Comparison.projective_iff π).mp hπ
  have : IsProper c := IsProjective.isProper c
  have : IsProper π := IsProjective.isProper π
  obtain ⟨j, hj⟩ := hη
  obtain ⟨U, hu, g, he, hg⟩ := spread_out_of_isGermInjective'
    (𝟙 C) π (x := genericPoint C) (j.inv ≫ x) (by
      rw [Category.comp_id, Category.assoc, e, ← hj, j.inv_hom_id_assoc])
  rw [Category.comp_id] at hg
  have : IsDominant U.ι := by
    constructor
    rw [DenseRange, Scheme.Opens.range_ι]
    exact U.isOpen.dense ⟨_, hu⟩
  obtain ⟨f, rfl, hf⟩ := Transcendence.PeriodRelations.GoodCurve.extend c (π ≫ c) U.ι g
    (by rw [← Category.assoc, hg])
  refine ⟨f, ?_, ext_of_isDominant_of_isSeparated c
    (by rw [Category.assoc, hf, Category.id_comp]) U.ι
    (by rw [← Category.assoc, hg, Category.comp_id])⟩
  rw [← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι] at he
  rw [← hj, Category.assoc, ← he, j.hom_inv_id_assoc]

variable [CharZero k] [Algebra.EssFiniteType ℤ k]

private lemma marked_finite [GeometricallyIntegral c] [GeometricallyIntegral (π ≫ c)]
    (hc : Projective c) (hπ : Projective π)
    (ih : ∀ (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L], Finiteness L)
    (hη : IsGenericInclusion η) {B : Set Z} (hB : IsClosed B) (props : PairFacts (π ≫ c) B)
    {p : X ⟶ Spec (.of K)} {j : X ⟶ Z} (sq : IsPullback j p π η)
    {P : Set (Spec (.of K) ⟶ X)} (hP : Admissible p (j ⁻¹' B) P) :
    Set.Finite {x ∈ P | val x ∉ j ⁻¹' exceptionalLocus (π ≫ c) B} := by
  have : IsProjective c := (Comparison.projective_iff c).mp hc
  have : IsProjective π := (Comparison.projective_iff π).mp hπ
  have : IsProper c := IsProjective.isProper c
  have : IsProper π := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian c
  let H := {f : C ⟶ Z | f ≫ π = 𝟙 C ∧
    f (genericPoint C) ∉ exceptionalLocus (π ≫ c) B ∧ ∃ x ∈ P, x ≫ j = η ≫ f}
  have sec (f) (hf : f ∈ H) : f ≫ π = 𝟙 C := hf.1
  obtain ⟨U, hU, ctrl⟩ := control hη hB sq hP sec (fun _ hf => hf.2.2)
  have dim := Mark.dim_of_smooth_curve c
  obtain ⟨fin, -⟩ := curve_finite c dim U.isOpen.isClosed_compl
    (fun e => e.ge (Set.mem_univ _) hU)
  have hH : H.Finite := by
    have := curve_nontrivial dim
    obtain ⟨N, h⟩ := one_point_for_sections c hc π hπ hB props fin H (fun f hf =>
      ⟨sec f hf, fun z hx hy => ctrl.avoid f hf z hy hx,
        fun e => hf.2.1 (e.ge (Set.mem_univ _))⟩)
    obtain ⟨L, _, _, _, t, _, eq, hd⟩ := high_point c U hU (N + 1)
    obtain ⟨good, inj⟩ := h (t ≫ U.ι) eq hd
    have := Algebra.EssFiniteType.comp ℤ k L
    exact (ctrl.finite hπ hB props (ih L) t sec good).of_finite_image inj
  have := hη.isPreimmersion
  have := sq.mono_fst_of_mono
  refine Set.Finite.of_finite_image (f := (· ≫ j)) ((hH.image (η ≫ ·)).subset ?_)
    (fun _ _ _ _ => (cancel_mono j).mp)
  rintro _ ⟨x, ⟨hx, good⟩, rfl⟩
  obtain ⟨f, e, ef⟩ := section_extend hc hπ hη (x ≫ j) (by
    rw [Category.assoc, sq.w, ← Category.assoc, hP.rational x hx, Category.id_comp])
  refine ⟨f, ⟨ef, ?_, x, hx, e.symm⟩, e⟩
  let o : Spec (.of K) := IsLocalRing.closedPoint K
  rw [← hη.apply_eq o, ← Scheme.Hom.comp_apply, e]
  exact good

variable (c) in
/-- Marking and then specializing the total space reduces Lang finiteness over the
function field to the finite extensions of the constant field. -/
public lemma specialize_step [GeometricallyIntegral c] [CharZero K] (hc : Projective c)
    (exc : ∀ {Y : Scheme.{0}} (q : Y ⟶ Spec (.of k)) [GeometricallyIntegral q], Projective q →
      ∀ {B : Set Y}, IsClosed B → B ≠ Set.univ → Pair q B → PairFacts q B)
    (mark : TotalSpaceMarking) (hη : IsGenericInclusion η)
    (ih : ∀ (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L], Finiteness L) :
    ¬ Problem K := by
  rintro ⟨X, p, hp, _, _, D, hD, neD, genD, P, hP, -, many⟩
  obtain ⟨Z, π, j, B, hπ, _, _, sq, hB, neB, rfl, genB⟩ := mark c hc hη p hp hD neD genD
  have hq : Projective (π ≫ c) := (Comparison.projective_iff _).mpr
    (letI := (Comparison.projective_iff _).mp hπ
     letI := (Comparison.projective_iff _).mp hc
     IsProjective.comp π c)
  have props := exc (π ≫ c) hq hB neB genB
  apply many _ (props.closed.preimage j.continuous) _
    (marked_finite hc hπ ih hη hB props sq hP)
  intro e
  refine props.ne_univ (Set.eq_univ_of_forall fun z =>
    closure_minimal ?_ props.closed (j.denseRange z))
  exact Set.preimage_eq_univ_iff.mp e

omit [Field k] [Field K] [IsIntegral C] [SmoothOfRelativeDimension 1 c] [CharZero k]
  [Algebra.EssFiniteType ℤ k] in
/-- A regular function field is treated by specialization on its auxiliary projective curve. -/
public theorem curve_specialization_of_marking
    (facts : ∀ {E : Type} [Field E] [CharZero E] [Algebra.EssFiniteType ℚ E]
      {Y : Scheme.{0}} (q : Y ⟶ Spec (.of E)) [GeometricallyIntegral q], Projective q →
        ∀ {B : Set Y}, IsClosed B → B ≠ Set.univ → Pair q B → PairFacts q B)
    (mark : TotalSpaceMarking) :
    CurveSpecialization := by
  intro E L _ _ _ _ _ _ _ _ tr constants ih
  have : Algebra.EssFiniteType ℤ ℚ := .of_isLocalization ℚ (nonZeroDivisors ℤ)
  have : Algebra.EssFiniteType ℤ E := Algebra.EssFiniteType.comp ℤ ℚ E
  obtain ⟨C, _, c, hc, _, _, η, hη⟩ := exists_projective_curve_model tr constants
  exact specialize_step c hc (fun q => facts q) mark hη ih

end AbcDConjecture.Vojta.Geometry.Lang
