/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Marking.GenericInclusions
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.EssentialFiniteness
import AbcDConjecture.Transcendence.Geo.Point.Basic
import AbcDConjecture.Transcendence.Geo.Point.Residue
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Resolution.Main
import AbcDConjecture.Transcendence.Geo.Resolution.Spec
import AbcDConjecture.Transcendence.Geo.Smooth.Basic
import AbcDConjecture.Transcendence.Geo.Smooth.Criterion
import AbcDConjecture.Transcendence.Geo.Smooth.Defs
import AbcDConjecture.Transcendence.Geo.Smooth.Dimension
import AbcDConjecture.Transcendence.Geo.Smooth.DimensionSmooth
import AbcDConjecture.Transcendence.Geo.Smooth.Reduced
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Lang.Specialization
import AbcDConjecture.Vojta.Geometry.Scheme.GeometricIntegrality
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Auxiliary curves for specialization

A regular extension of transcendence degree one in characteristic zero has a smooth projective
geometrically integral curve model.
-/

open _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry CategoryTheory
open AbcDConjecture.Transcendence
open AbcDConjecture.AlgebraicGeometry.Scheme (pt)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom
  (rdim rdim_eq_dim resTrdeg resTrdeg_comp_of_isPreimmersion smoothAt
    smoothOfRelativeDimension_iff_rdim)

namespace AbcDConjecture.Vojta.Geometry.Lang

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma curve_dim {C : Scheme.{0}} [IsIntegral C]
    (c : C ⟶ Sp k) [Smooth c] (tr : Algebra.trdeg k K = 1)
    {η : Sp K ⟶ C} (hη : IsGenericInclusion η)
    (e : η ≫ c = Sp.map (algebraMap k K)) : SmoothOfRelativeDimension 1 c := by
  have := hη.isPreimmersion
  let x : Sp K := IsLocalRing.closedPoint K
  have ht : resTrdeg c (η x) = 1 := by
    rw [← resTrdeg_comp_of_isPreimmersion, e, resTrdeg,
      Sp.map_pt, Sp.toRingHom_pt, AbcDConjecture.RingHom.trdegENat_comp_field,
      AbcDConjecture.RingHom.trdegENat_of_surjective (Scheme.pt.surjective_toRingHom_ptRes x),
      AbcDConjecture.RingHom.trdegENat_algebraMap, tr, add_zero]
    exact map_one _
  have hr : rdim c (η x) = 1 := by
    apply Nat.cast_injective (R := ℕ∞)
    have hm : IsMax (genericPoint C) := fun {z} _ => genericPoint_specializes z
    rw [(smoothAt c _).rdim_eq_resTrdeg_add_coheight, ht, hη.apply_eq,
      Order.coheight_eq_zero.mpr hm, add_zero, Nat.cast_one]
  refine smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, fun y => ?_⟩
  rw [← hr]
  exact_mod_cast (rdim_eq_dim c y).trans (rdim_eq_dim c _).symm

variable [CharZero k] [Algebra.EssFiniteType k K]

private lemma smooth_projective_model :
    ∃ (C : Scheme.{0}) (c : C ⟶ Sp k) (η : Sp K ⟶ C),
      IsProjective c ∧ Smooth c ∧ IsDominant η ∧ Mono η ∧
        η ≫ c = Sp.map (algebraMap k K) := by
  obtain ⟨R, _, _⟩ := finite_subalg k K
  let p := Sp.map (algebraMap k R)
  let a := Sp.map (algebraMap R K)
  have : LocallyOfFiniteType p :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFinitePresentation p :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ‹_›
  have : IsPreimmersion a := .of_isLocalization (nonZeroDivisors R)
  have : IsDominant a := by
    constructor
    change DenseRange (PrimeSpectrum.comap (algebraMap R K))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)]
    exact bot_le
  obtain ⟨x, hx⟩ := a.denseRange.exists_mem_open p.smoothLocus.isOpen
    p.dense_smoothLocus_of_perfectField.nonempty
  obtain ⟨_, ⟨U : (Sp R).Opens, hU, rfl⟩, hxU, sub⟩ :=
    (Sp R).isBasis_affineOpens.exists_subset_of_mem_open hx p.smoothLocus.isOpen
  have : IsAffine U.toScheme := hU
  have hs : Smooth (U.ι ≫ p) := by
    rw [← AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff,
      ← AlgebraicGeometry.Scheme.Hom.preimage_smoothLocus_eq U.ι p]
    exact top_unique fun y _ => sub y.property
  let b := IsOpenImmersion.lift U.ι a (by
    rw [AlgebraicGeometry.Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x])
  have e : b ≫ U.ι = a := IsOpenImmersion.lift_fac ..
  have : Mono b := mono_of_mono_fac e
  have : IsDominant (b ≫ U.ι) := by rw [e]; infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion b U.ι
  let := Resolution.assemblyStep
  obtain ⟨M, proj, -⟩ := Resolution.compactifyAffine _ hs
  have : IsDominant M.j := ⟨M.dense⟩
  refine ⟨M.Y, M.π, b ≫ M.j, proj, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [Category.assoc, M.over, ← Category.assoc, e]
  unfold a p
  rw [← Sp.map_comp, ← IsScalarTower.algebraMap_eq]

/-- A regular extension of transcendence degree one has a smooth projective
geometrically integral curve model, with the given field as its generic point. -/
public lemma exists_projective_curve_model (tr : Algebra.trdeg k K = 1)
    (constants : ∀ x : K, IsAlgebraic k x → ∃ y, algebraMap k K y = x) :
    ∃ (C : Scheme.{0}) (_ : IsIntegral C) (c : C ⟶ Spec (.of k)),
      Projective c ∧ GeometricallyIntegral c ∧ SmoothOfRelativeDimension 1 c ∧
        ∃ η : Spec (.of K) ⟶ C, IsGenericInclusion η := by
  obtain ⟨C, c, η, proj, _, _, _, e⟩ := smooth_projective_model (k := k) (K := K)
  have := AbcDConjecture.AlgebraicGeometry.Smooth.isReduced c
  have : QuasiCompact η := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  have geom : GeometricallyIntegral c :=
    geom_integral_of_dominant c η (by rw [e]; exact geom_integral_of_regular constants)
  have := GeometricallyIntegral.isIntegral_of_subsingleton c
  have hη := IsGenericInclusion.of_isDominant η
  exact ⟨C, ‹_›, c, (Comparison.projective_iff c).mpr proj, geom, curve_dim c tr hη e, η, hη⟩

end AbcDConjecture.Vojta.Geometry.Lang
