/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Smooth.Defs
public import AbcDConjecture.Vojta.Geometry.Birational.Hartogs
public import AbcDConjecture.Vojta.Geometry.Birational.Morphism
public import AbcDConjecture.Vojta.Geometry.Birational.Resolution
public import AbcDConjecture.Vojta.Geometry.Exceptional.Framed.LogGeneralType
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalComparison
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import AbcDConjecture.Transcendence.Geo.Proj.AmplePowers
import AbcDConjecture.Transcendence.Geo.Smooth.Basic
import AbcDConjecture.Vojta.Geometry.Birational.Existence
import AbcDConjecture.Vojta.Geometry.Birational.IsomorphismLocus
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionTransport
import AbcDConjecture.Vojta.Geometry.LineBundle.BaseChange
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Independence of resolution

The comparison section for a proper birational morphism is invertible on its
isomorphism locus. Descent of sections across the exceptional locus then
identifies log bigness on projective pairs. Common resolutions give independence
of the chosen resolution, and transport of resolutions gives stability of log
general type under field extensions.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory Limits
open AbcDConjecture.AlgebraicGeometry (Sp IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (EtaleAt lineMap)

namespace AbcDConjecture.Vojta.Geometry

variable {k K : Type} [Field k] [Field K] {X Y : Scheme.{0}}

lemma etaleAt_of_mem_isoLocus {f : Y ⟶ X} {y : Y} (h : f y ∈ isoLocus f) : EtaleAt f y := by
  apply AbcDConjecture.AlgebraicGeometry.Scheme.Hom.EtaleAt.of_open
    (f := (f ⁻¹ᵁ isoLocus f).ι) (x := ⟨y, h⟩)
  rw [← morphismRestrict_ι]
  exact AbcDConjecture.AlgebraicGeometry.Scheme.Hom.etaleAt _ _

namespace CanonicalSpec

variable (canon : CanonicalSpec)
include canon

variable {π : X ⟶ Sp k} {D : Set X}

lemma discrepancy_effExceptional (f : Y ⟶ X)
    [Smooth π] [PreconnectedSpace X] [PreconnectedSpace Y]
    (h : NC π D) (h' : SNC (f ≫ π) (f ⁻¹' D)) :
    EffExceptional f (logCanonical (f ≫ π) (f ⁻¹' D) / lineMap f (logCanonical π D)) := by
  have := h'.smooth
  obtain ⟨s, hs, hu⟩ := canon.discrepancy f h h' (constRdim _) (constRdim _)
  exact ⟨s, hs, fun y hy ↦ hu y (etaleAt_of_mem_isoLocus hy)⟩

lemma qEff_resolves_iff {f : Y ⟶ X} [IsIntegral X] [Smooth π] [IsSeparated π]
    (h : NC π D) (hf : Resolves π D f) (n : ℕ) (H : Line X) :
    QEff (logCanonical (f ≫ π) (f ⁻¹' D) ^ n / lineMap f H) ↔
      QEff (logCanonical π D ^ n / H) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := hf.integral
  have := hf.proper
  exact ((canon.discrepancy_effExceptional f h hf.snc).pow_div n H).qEff_iff
    (normal_of_smooth π) hf.birat

lemma big_resolves_iff {f : Y ⟶ X} [IsIntegral X] [Smooth π] [IsProjective π]
    (h : NC π D) (hf : Resolves π D f) :
    Big (logCanonical (f ≫ π) (f ⁻¹' D)) ↔ Big (logCanonical π D) := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := hf.integral
  have := hf.proper
  obtain ⟨H, hH⟩ := IsProjective.exists_isAmple π
  have := hH.compactSpace
  exact (canon.discrepancy_effExceptional f h hf.snc).big_iff (normal_of_smooth π)
    hf.birat hH.big

lemma logGeneral_iff [CharZero k] {f : Y ⟶ X} [IsSeparated π] (hf : Resolves π D f) :
    LogGeneral π D ↔ Big (logCanonical (f ≫ π) (f ⁻¹' D)) := by
  refine ⟨?_, fun h ↦ ⟨Y, f, hf, h⟩⟩
  rintro ⟨Y', f', hf', h⟩
  obtain ⟨Z, b, b', hb, hb', e⟩ := hf.common hf'
  have := hf.integral
  have := hf'.integral
  have := hf.projective
  have := hf'.projective
  have := hf.snc.smooth
  have := hf'.snc.smooth
  apply (canon.big_resolves_iff hf.snc.nc hb).mp
  change Big (logCanonical _ ((b ≫ f) ⁻¹' D))
  rw [← Category.assoc, e, Category.assoc]
  exact (canon.big_resolves_iff hf'.snc.nc hb').mpr h

omit canon in
lemma charZero [CharZero k] (i : Sp K ⟶ Sp k) : CharZero K :=
  letI : Algebra k K := (Sp.pre i).toAlgebra
  charZero_of_injective_algebraMap (algebraMap k K).injective

section

variable {i : Sp K ⟶ Sp k} {π' : Y ⟶ Sp K} {p : Y ⟶ X}
  [IsProjective π] [IsIntegral X]

lemma qEff_baseChange [Smooth π] (h : NC π D)
    (hb : IsPullback p π' π i) (n : ℕ) (H : Line X) :
    QEff (logCanonical π' (p ⁻¹' D) ^ n / lineMap p H) ↔
      QEff (logCanonical π D ^ n / H) := by
  obtain ⟨σ, rfl⟩ := Spec.map_surjective i
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  rw [← qEff_baseChange_iff (σ := (σ.hom : k →+* K)) _ hb, map_div, map_pow]
  simp only [div_eq_mul_inv]
  exact (((canon.logCanonical_baseChange hb h (constRdim _)).pow n).mul (.refl _)).qEff_iff

lemma big_baseChange [IrreducibleSpace Y] [Smooth π] (h : NC π D)
    (hb : IsPullback p π' π i) :
    Big (logCanonical π' (p ⁻¹' D)) ↔ Big (logCanonical π D) := by
  obtain ⟨σ, rfl⟩ := Spec.map_surjective i
  exact (canon.logCanonical_baseChange hb h (constRdim _)).big_iff.trans
    (big_baseChange_iff (σ := (σ.hom : k →+* K)) _ hb)

end

variable [CharZero k] [IsProper π] [GeometricallyIntegral π]

lemma logGeneral_baseChange {i : Sp K ⟶ Sp k} {π' : Y ⟶ Sp K} {p : Y ⟶ X}
    (hD : IsClosed D) (hD' : D ≠ Set.univ) (hb : IsPullback p π' π i) :
    LogGeneral π' (p ⁻¹' D) ↔ LogGeneral π D := by
  have := charZero i
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  obtain ⟨V, f, hf⟩ := exists_resolves π hD hD'
  have h := IsPullback.of_hasPullback f p
  have hf' := hf.baseChange hb h
  have : IsProper π' := MorphismProperty.of_isPullback hb inferInstance
  rw [canon.logGeneral_iff hf', canon.logGeneral_iff hf]
  have := hf.integral
  have := hf'.integral
  have := hf.projective
  have := hf.snc.smooth
  change Big (logCanonical _ ((pullback.snd f p ≫ p) ⁻¹' D)) ↔ _
  rw [← h.w]
  exact canon.big_baseChange hf.snc.nc (h.paste_vert hb)

lemma geom_iff (hD : IsClosed D) (hD' : D ≠ Set.univ) :
    GeomLogGeneral π D ↔ LogGeneral π D :=
  canon.logGeneral_baseChange hD hD' (.of_hasPullback π (geomBase k))

end CanonicalSpec
end AbcDConjecture.Vojta.Geometry
