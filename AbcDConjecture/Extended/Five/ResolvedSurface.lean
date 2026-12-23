/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Geometry.Hyperplane
public import AbcDConjecture.Vojta.Comparison.LogCanonical
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
import AbcDConjecture.Extended.Five.Dimension
import AbcDConjecture.Extended.Five.FramedTwist
import AbcDConjecture.Extended.Five.SurfaceSection
import AbcDConjecture.Geometry.LogDet.SchemeData
import AbcDConjecture.Geometry.Threshold.ModelComparison
import AbcDConjecture.Geometry.Threshold.NondegenerateResolution
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionComparison
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionTransport
import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
import AbcDConjecture.Vojta.Geometry.LineBundle.BaseChange
import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalComparison
import AbcDConjecture.Vojta.Geometry.Logarithmic.Discrepancy
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import AbcDConjecture.Vojta.Statements
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.Topology.KrullDimension

/-! # Cubic effectivity on the resolved surface stratum of Theorem 7.1 -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap comp_lineMap)
open AbcDConjecture.Transcendence.LineBundle (Isomorphic)

namespace AbcDConjecture.Extended

open Threshold Vojta.Geometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Over the algebraic closure the coordinate sections give effectivity directly. -/
private theorem five_resolved_surface_algClosed {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {Y V : Scheme.{0}} [IsIntegral Y] (i : Y ⟶ Proj (homogeneousSubmodule (Fin 4) k))
    [IsClosedImmersion i] (hd : topologicalKrullDim Y = 2)
    (ho : ¬ Set.range i ⊆ coordinateBoundary k 4 ∪ subsumLocus k 4)
    (f : V ⟶ Y) (hf : Vojta.Resolution (i ≫ projection k 4) (i ⁻¹' coordinateBoundary k 4) f)
    (H : Line (Proj (homogeneousSubmodule (Fin 4) k)))
    (hH : Vojta.LineOf (referenceDivisor k 4) (Bridge.sheaf H)) :
    Eff (logCanonical (f ≫ i ≫ projection k 4) (f ⁻¹' (i ⁻¹' coordinateBoundary k 4)) ^ 3 /
      lineMap (f ≫ i) H) := by
  let π := f ≫ i ≫ projection k 4
  let : IsIntegral V := hf.1
  let : Smooth π := hf.2.1
  let := LogDet.fieldScalars π
  let Δ := Scheme.IdealSheafData.vanishingIdeal (.closure (f ⁻¹' (i ⁻¹' coordinateBoundary k 4)))
  have hΔ : Vojta.HasSimpleNormalCrossings Δ := hf.2.2.2.2
  have hi : Vojta.IsPositiveDimensionalSubvariety i := ⟨inferInstance, inferInstance, by
    rw [hd]; decide⟩
  obtain ⟨-, d, -, hdY, hdV, htr, s, hne, hs, hsub, hbase, hboundary, r, hadj, hr⟩ :=
    resolution_coord_sections k 4 (by decide) _ hH i hi ho f hf
  have hd₂ : d = 2 := by exact_mod_cast hdY.symm.trans hd
  subst d
  have hfield : Algebra.trdeg k (IntermediateField.adjoin k (Set.range r)) = 2 := by
    rw [hadj, IntermediateField.topEquiv.trdeg_eq]
    exact htr
  have hL := (Vojta.Comparison.represents_sheaf H).pull (f ≫ i)
  obtain ⟨B, hB, hLB, t, ht⟩ := five_surface_section π hf.2.2.1 hdV Δ hΔ _ hL.line s hne hs hbase
    hboundary ⟨r, hr, hfield⟩ hsub
  have hD : IsClosed (coordinateBoundary k 4) := ProjectiveSpectrum.isClosed_zeroLocus _ _
  exact (framed_eff_and_pad (Vojta.Comparison.represents_logK (hD.preimage i.continuous) hf)
    hL hB hLB 3 t ht).1

/-- On an actual resolution of a nondegenerate five-coordinate surface over any characteristic-zero
field, the framed cubic log-canonical twist is effective, as in the proof of Theorem 7.1. -/
public theorem five_resolved_surface {k : Type} [Field k]
    [CharZero k] {Y V : Scheme.{0}} (i : Y ⟶ Proj (homogeneousSubmodule (Fin 4) k))
    [IsClosedImmersion i] [GeometricallyIntegral (i ≫ projection k 4)]
    (hd : topologicalKrullDim Y = 2)
    (ho : ¬ Set.range i ⊆ coordinateBoundary k 4 ∪ subsumLocus k 4)
    (f : V ⟶ Y) (hf : Vojta.Resolution (i ≫ projection k 4) (i ⁻¹' coordinateBoundary k 4) f)
    (H : Line (Proj (homogeneousSubmodule (Fin 4) k)))
    (hH : Vojta.LineOf (referenceDivisor k 4) (Vojta.Geometry.Bridge.sheaf H)) :
    Vojta.Geometry.Eff ((Vojta.Geometry.logCanonical (f ≫ i ≫ projection k 4)
      (f ⁻¹' (i ⁻¹' coordinateBoundary k 4))) ^ 3 / lineMap (f ≫ i) H) := by
  let K := AlgebraicClosure k
  let e := Spec.algebraMap k K
  let π := projection k 4
  let π' := projection K 4
  let D := coordinateBoundary k 4
  let D' := coordinateBoundary K 4
  obtain ⟨-, -, -, -, -, hD, -, -, hchange⟩ := model k 4 (by decide)
  obtain ⟨q, sqX, hqD, hqB, hqH⟩ := hchange K
  let p := pullback.fst i q
  let j := pullback.snd i q
  let b := pullback.fst f p
  let g := pullback.snd f p
  have sqY₀ : IsPullback p j i q := IsPullback.of_hasPullback i q
  have sqY : IsPullback p (j ≫ π') (i ≫ π) e := sqY₀.paste_vert sqX
  have sqV₀ : IsPullback b g f p := IsPullback.of_hasPullback f p
  have sqV : IsPullback b (g ≫ j ≫ π') (f ≫ i ≫ π) e := sqV₀.paste_vert sqY
  have : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (pullback.snd i q))
  have : IsIntegral (pullback i q) := GeometricallyIntegral.geometrically_isIntegral _ _ _ sqY
  have : Surjective p := MorphismProperty.of_isPullback sqY.flip inferInstance
  have hjD : j ⁻¹' D' = p ⁻¹' (i ⁻¹' D) := by
    rw [show D' = q ⁻¹' D from hqD.symm]
    change (j ≫ q) ⁻¹' D = (p ≫ i) ⁻¹' D
    rw [sqY₀.w]
  have hjopen : ¬ Set.range j ⊆ D' ∪ subsumLocus K 4 := by
    intro hj
    apply ho
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := p.surjective y
    have hz := hj (Set.mem_range_self z)
    rw [show D' = q ⁻¹' D from hqD.symm, ← hqB, ← Set.preimage_union] at hz
    change (j ≫ q) z ∈ D ∪ subsumLocus k 4 at hz
    rwa [← sqY₀.w] at hz
  -- The projection of the geometric surface back to the original is integral and surjective.
  have hd' : topologicalKrullDim ↥(pullback i q : Scheme) = 2 := by
    have : IsIntegralHom e := IsIntegralHom.SpecMap_iff.mpr
      (algebraMap_isIntegral_iff.mpr inferInstance)
    have : IsIntegralHom p := MorphismProperty.of_isPullback sqY.flip inferInstance
    exact (dim_eq_of_integral_surjective p).trans hd
  have hres := (Vojta.Comparison.resolution_iff (hD.preimage i.continuous)).mp hf
  have hjClosed : IsClosed (j ⁻¹' D') := by
    rw [hjD]
    exact (hD.preimage i.continuous).preimage p.continuous
  have hg : Vojta.Resolution (j ≫ π') (j ⁻¹' D') g := by
    apply (Vojta.Comparison.resolution_iff hjClosed).mpr
    rw [hjD]
    exact hres.baseChange sqY sqV₀
  obtain ⟨iso⟩ := (Vojta.Comparison.represents_sheaf H).pull q
  have hH' : Vojta.LineOf (referenceDivisor K 4) (Bridge.sheaf (lineMap q H)) :=
    (Vojta.Comparison.lineOf_iso iso).mp (hqH _ hH)
  have heff := five_resolved_surface_algClosed j hd' hjopen g hg (lineMap q H) hH'
  -- Identify both factors of the geometric twist with the corresponding pullbacks.
  have hD' : g ⁻¹' (j ⁻¹' D') = b ⁻¹' (f ⁻¹' (i ⁻¹' D)) := by
    rw [hjD]
    change (g ≫ p) ⁻¹' (i ⁻¹' D) = (b ≫ f) ⁻¹' (i ⁻¹' D)
    rw [sqV₀.w]
  have hline : lineMap (g ≫ j) (lineMap q H) = lineMap b (lineMap (f ≫ i) H) := by
    rw [← MonoidHom.comp_apply, ← comp_lineMap, Category.assoc, ← sqY₀.w,
      ← Category.assoc, ← sqV₀.w, Category.assoc, comp_lineMap, MonoidHom.comp_apply]
  let : IsIntegral V := hf.1
  let : Smooth (f ≫ i ≫ π) := hf.2.1
  let := hres.proper_comp
  let := QuasiCompact.compactSpace_of_compactSpace (f ≫ i ≫ π)
  let := quasiSeparatedSpace_of_quasiSeparated (f ≫ i ≫ π)
  have hlog := canonicalSpec.logCanonical_baseChange sqV hres.snc.nc (constRdim (f ≫ i ≫ π))
  apply (eff_baseChange_iff _ sqV).mp
  rw [hD', hline, div_eq_mul_inv] at heff
  simpa only [div_eq_mul_inv, map_mul, map_pow, map_inv] using
    heff.of_isomorphic ((hlog.pow 3).mul (Isomorphic.refl _))

end AbcDConjecture.Extended
