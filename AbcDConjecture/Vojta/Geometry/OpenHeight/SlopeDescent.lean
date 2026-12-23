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
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.Data.Set.Image
import AbcDConjecture.Vojta.Comparison.LineBundle
import AbcDConjecture.Vojta.Comparison.Numerical
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Exceptional.BaseChange
import AbcDConjecture.Vojta.Geometry.OpenHeight.Bound
import AbcDConjecture.Vojta.Geometry.OpenHeight.GeometricComponents
import AbcDConjecture.Vojta.KrullDimension
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.RingEquiv
import Mathlib.AlgebraicGeometry.Geometrically.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Closure
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Sober

/-!
# Geometric presentations for the open height bound

Algebraic extension in characteristic zero preserves the reduced boundary and its simple normal
crossings. A component of the base-changed resolution resolves its positive-dimensional image. The
image meets the geometric open, so the threshold bounds its slope.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.Vojta.Geometry.OpenHeight

variable {K L : Type} [Field K] [Field L] {X Y V X' P : Scheme.{0}}

private lemma tensor_reduced_of_algebraic [CharZero K] [Algebra K L] [Algebra.IsAlgebraic K L]
    (F : Type) [Field F] [Algebra K F] : _root_.IsReduced (TensorProduct K F L) := by
  apply IsReduced.tensorProduct_of_flat_of_forall_fg
  intro B hB
  have hfg : Algebra.FiniteType K B := (Subalgebra.fg_iff_finiteType B).mp hB
  let : Field B := (B.isField_of_algebraic).toField
  have : Algebra.Etale K B := ⟨Algebra.FormallyEtale.of_isSeparable K B,
    Algebra.FinitePresentation.of_finiteType.mp hfg⟩
  obtain ⟨ι, _, A, _, _, e, _⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod (K := F) (A := TensorProduct K F B)).mp inferInstance
  exact isReduced_of_injective e e.injective

private lemma geometricallyReduced_algebraMap [CharZero K] [Algebra K L]
    [Algebra.IsAlgebraic K L] : GeometricallyReduced (Spec.algebraMap K L) := by
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing]
  intro F _ _ Z q p sq
  have : _root_.IsReduced (TensorProduct K F L) := tensor_reduced_of_algebraic F
  let e := sq.flip.isoPullback ≪≫ (pullbackSpecIso K F L)
  exact (ObjectProperty.prop_iff_of_iso (P := AlgebraicGeometry.IsReduced) e).mpr inferInstance

private lemma idealAt_comap {A B : Scheme.{0}} (I : B.IdealSheafData) (q : A ⟶ B) (a : A) :
    idealAt (I.comap q) a = (idealAt I (q a)).map (q.stalkMap a).hom :=
  AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap I q a

private lemma isReduced_vanishing_subscheme {A : Scheme.{0}} (E : Set A) :
    AlgebraicGeometry.IsReduced (Scheme.IdealSheafData.vanishingIdeal (.closure E)).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure E)
  apply (IsReduced.iff_of_openCover _ I.subschemeCover.openCover).mpr
  intro U
  exact (affine_isReduced_iff _).mpr ((Ideal.isRadical_iff_quotient_reduced _).mp
    (PrimeSpectrum.isRadical_vanishingIdeal _))

/-- The reduced inverse boundary commutes with algebraic extension in characteristic zero.
Here the inverse boundary is closed, as for the resolution of a closed pair. -/
theorem reduced_boundary_algebraic [CharZero K] [Algebra K L] [Algebra.IsAlgebraic K L]
    {π : X ⟶ Spec (.of K)} [IsLocallyNoetherian X] {π' : X' ⟶ Spec (.of L)}
    {q : X' ⟶ X} (sq : IsPullback q π' π (Spec.algebraMap K L)) {D : Set X}
    (hD : IsClosed D) :
    (Scheme.IdealSheafData.vanishingIdeal (.closure D)).comap q =
      Scheme.IdealSheafData.vanishingIdeal (.closure (q ⁻¹' D)) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure D)
  have : AlgebraicGeometry.IsReduced I.subscheme := isReduced_vanishing_subscheme D
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have : Flat (Spec.algebraMap K L) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : GeometricallyReduced (Spec.algebraMap K L) := geometricallyReduced_algebraMap
  have : Flat q := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  have : GeometricallyReduced q :=
    MorphismProperty.of_isPullback (P := @GeometricallyReduced) sq.flip inferInstance
  have : AlgebraicGeometry.IsReduced (I.comap q).subscheme :=
    (ObjectProperty.prop_iff_of_iso (P := AlgebraicGeometry.IsReduced) (I.comapIso q)).mpr
      inferInstance
  have hrad : (I.comap q).radical = I.comap q := by
    apply Scheme.IdealSheafData.ext
    funext U
    rw [Scheme.IdealSheafData.radical_ideal]
    apply Ideal.IsRadical.radical
    apply (Ideal.isRadical_iff_quotient_reduced _).mpr
    exact isReduced_of_injective ((I.comap q).subschemeObjIso U).inv.hom
      ((I.comap q).subschemeObjIso U).symm.commRingCatIsoToRingEquiv.injective
  change I.comap q = Scheme.IdealSheafData.vanishingIdeal (.closure (q ⁻¹' D))
  rw [← hrad, ← Scheme.IdealSheafData.vanishingIdeal_support]
  congr 1
  apply SetLike.coe_injective
  rw [Scheme.IdealSheafData.support_comap]
  change q ⁻¹' (I.support : Set X) = closure (q ⁻¹' D)
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  change q ⁻¹' closure D = closure (q ⁻¹' D)
  rw [hD.closure_eq, (hD.preimage q.continuous).closure_eq]

/-- A flat integral morphism preserves the dimensions of the local rings: going down lifts
chains of generalizations, and incomparability prevents a strict step from collapsing. -/
theorem stalk_dimension_flat_integral {A B : Scheme.{0}} (q : A ⟶ B) [Flat q] [IsIntegralHom q]
    (a : A) : ringKrullDim (A.presheaf.stalk a) = ringKrullDim (B.presheaf.stalk (q a)) := by
  let := specializationOrder A
  let := specializationOrder B
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight]
  have hm : StrictMono q := by
    intro x y h
    have hs : y ⤳ x := h.le
    exact lt_of_le_of_ne (hs.map q.continuous) (fun he ↦
      h.ne (eq_of_specializes_of_isIntegralHom q hs he.symm).symm)
  congr 1
  apply Order.coheight_eq_of_strictMono q hm
  intro x y hy
  obtain ⟨z, hz, he⟩ := Flat.generalizingMap (f := q) (show y ⤳ q x from hy.le)
  exact ⟨z, lt_of_le_of_ne hz (fun e ↦ hy.ne ((congrArg q e).trans he)), he⟩

private lemma maximalIdeal_of_no_generalization {A : Scheme.{0}} (I : A.IdealSheafData)
    [AlgebraicGeometry.IsReduced I.subscheme] (a : I.subscheme)
    (ha : ∀ b : I.subscheme, b ⤳ a → b = a) :
    idealAt I (I.subschemeι a) = IsLocalRing.maximalIdeal (A.presheaf.stalk (I.subschemeι a)) := by
  obtain ⟨T, hT, hle⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure ({a} : Set I.subscheme)) isIrreducible_singleton.closure
  let b := (genericPoints.ofComponent ⟨T, hT⟩).val
  have hb : IsGenericPoint b T := genericPoints.isGenericPoint_ofComponent ⟨T, hT⟩
  have e : b = a := ha b (hb.specializes (hle (subset_closure (Set.mem_singleton a))))
  have hcomp : closure ({a} : Set I.subscheme) ∈ irreducibleComponents I.subscheme := by
    rw [← e, hb.def]
    exact hT
  let : Field (I.subscheme.presheaf.stalk a) :=
    (isField_stalk_of_closure_mem_irreducibleComponents I.subscheme a hcomp).toField
  rw [Comparison.idealAt_eq_ker]
  exact IsLocalRing.ker_eq_maximalIdeal _ (I.subschemeι.stalkMap_surjective a)

private lemma map_maximalIdeal_of_integral_geometricallyReduced {A B : Scheme.{0}}
    [IsLocallyNoetherian B] (q : A ⟶ B) [IsIntegralHom q] [Flat q] [GeometricallyReduced q]
    (a : A) : (IsLocalRing.maximalIdeal (B.presheaf.stalk (q a))).map (q.stalkMap a).hom =
      IsLocalRing.maximalIdeal (A.presheaf.stalk a) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure {q a})
  have : AlgebraicGeometry.IsReduced I.subscheme := isReduced_vanishing_subscheme _
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have : AlgebraicGeometry.IsReduced (I.comap q).subscheme :=
    (ObjectProperty.prop_iff_of_iso (P := AlgebraicGeometry.IsReduced) (I.comapIso q)).mpr
      inferInstance
  have hmem : q a ∈ (I.support : Set B) := by
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact subset_closure (Set.mem_singleton (q a))
  have ha : a ∈ ((I.comap q).support : Set A) := by
    rwa [Scheme.IdealSheafData.support_comap]
  obtain ⟨b, hb⟩ := I.range_subschemeι.symm ▸ hmem
  obtain ⟨c, hc⟩ := (I.comap q).range_subschemeι.symm ▸ ha
  have hI (z : B) (hz : z ∈ (I.support : Set B)) : q a ⤳ z := by
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hz
    exact specializes_iff_mem_closure.mpr hz
  have hb' : idealAt I (q a) = IsLocalRing.maximalIdeal (B.presheaf.stalk (q a)) := by
    rw [← hb]
    apply maximalIdeal_of_no_generalization
    intro x hx
    have h1 := hx.map I.subschemeι.continuous
    have h2 := hI _ (I.range_subschemeι ▸ Set.mem_range_self x)
    exact I.subschemeι.isClosedEmbedding.injective (((hb ▸ h1).antisymm h2).eq.trans hb.symm)
  have hc' : idealAt (I.comap q) a = IsLocalRing.maximalIdeal (A.presheaf.stalk a) := by
    rw [← hc]
    apply maximalIdeal_of_no_generalization
    intro x hx
    let s := (I.comap q).subschemeι
    have h1 : s x ⤳ a := hc ▸ hx.map s.continuous
    have hx' : s x ∈ ((I.comap q).support : Set A) :=
      (I.comap q).range_subschemeι ▸ Set.mem_range_self x
    have h2 : q a ⤳ q (s x) := hI _ (by
      rwa [Scheme.IdealSheafData.support_comap] at hx')
    exact s.isClosedEmbedding.injective (hc ▸
      eq_of_specializes_of_isIntegralHom q h1 ((h1.map q.continuous).antisymm h2).eq)
  rw [← hb', ← hc', idealAt_comap]

/-- A closed simple normal-crossings boundary remains simple normal crossings after algebraic
extension in characteristic zero, including extension to an infinite algebraic closure. -/
theorem snc_boundary_algebraic [CharZero K] [Algebra K L] [Algebra.IsAlgebraic K L]
    {π : X ⟶ Spec (.of K)} [IsLocallyNoetherian X] {π' : X' ⟶ Spec (.of L)}
    {q : X' ⟶ X} (sq : IsPullback q π' π (Spec.algebraMap K L)) {D : Set X}
    (hD : IsClosed D) (hs : HasSimpleNormalCrossings (.vanishingIdeal (.closure D))) :
    HasSimpleNormalCrossings (.vanishingIdeal (.closure (q ⁻¹' D))) := by
  have : Flat (Spec.algebraMap K L) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : IsIntegralHom (Spec.algebraMap K L) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have : GeometricallyReduced (Spec.algebraMap K L) := geometricallyReduced_algebraMap
  have : Flat q := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  have : IsIntegralHom q :=
    MorphismProperty.of_isPullback (P := @IsIntegralHom) sq.flip inferInstance
  have : GeometricallyReduced q :=
    MorphismProperty.of_isPullback (P := @GeometricallyReduced) sq.flip inferInstance
  intro x
  rw [← reduced_boundary_algebraic sq hD, idealAt_comap]
  obtain ⟨ι, hι, z, hz, hm, hd, n, i, hi, hI⟩ := hs (q x)
  let h := (q.stalkMap x).hom
  have hflat : h.Flat := Flat.stalkMap q x
  let := h.toAlgebra
  have : Module.Flat (X.presheaf.stalk (q x)) (X'.presheaf.stalk x) :=
    RingHom.flat_algebraMap_iff.mp hflat
  have : IsLocalHom (algebraMap (X.presheaf.stalk (q x)) (X'.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (q.stalkMap x).hom)
  have hf := Module.FaithfullyFlat.of_flat_of_isLocalHom
    (A := X.presheaf.stalk (q x)) (B := X'.presheaf.stalk x)
  have hinj : Function.Injective h := (RingHom.faithfullyFlat_algebraMap_iff.mpr hf).injective
  refine ⟨ι, hι, h ∘ z, hinj.comp hz, ?_, (stalk_dimension_flat_integral q x).trans hd,
    n, i, hi, ?_⟩
  · rw [← map_maximalIdeal_of_integral_geometricallyReduced q x, hm, Ideal.map_span,
      Set.range_comp]
  · rw [hI, Ideal.map_span, Set.image_singleton, map_prod]
    rfl

private lemma surjective_of_proper_birat {g : V ⟶ Y} [IsProper g] (hg : Birat g) :
    Surjective g := by
  obtain ⟨U, j, _, _, _, _⟩ := hg
  have hle : Set.range (j ≫ g) ⊆ Set.range g := by
    rintro _ ⟨u, rfl⟩
    exact ⟨j u, rfl⟩
  have h := closure_minimal hle g.isClosedMap.isClosed_range
  rw [(j ≫ g).denseRange.closure_eq] at h
  exact ⟨fun y ↦ h (Set.mem_univ y)⟩

private lemma range_imageι_of_proper (g : V ⟶ X) [IsProper g] :
    Set.range g.imageι = Set.range g := by
  change Set.range g.ker.subschemeι = Set.range g
  rw [Scheme.IdealSheafData.range_subschemeι, g.support_ker,
    g.isClosedMap.isClosed_range.closure_eq]

private lemma integral_image_of_proper (g : V ⟶ X) [IsProper g] [IsIntegral V] :
    IsIntegral g.image := by
  have : AlgebraicGeometry.IsReduced g.image := by
    apply (IsReduced.iff_of_openCover _ g.ker.subschemeCover.openCover).mpr
    intro A
    apply (affine_isReduced_iff _).mpr
    apply (Ideal.isRadical_iff_quotient_reduced _).mp
    change (g.ker.ideal (show X.affineOpens from A)).IsRadical
    rw [g.ker_apply]
    exact Ideal.IsRadical.comap _ Ideal.isRadical_bot
  have : Surjective g.toImage := ⟨fun s ↦ by
    have hs : g.imageι s ∈ Set.range g := range_imageι_of_proper g ▸ Set.mem_range_self s
    obtain ⟨v, hv⟩ := hs
    refine ⟨v, g.imageι.isClosedEmbedding.injective ?_⟩
    rwa [← Scheme.Hom.comp_apply, g.toImage_imageι]⟩
  have : IrreducibleSpace g.image := g.toImage.surjective.irreducibleSpace g.toImage.continuous
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private lemma crossing_map_equiv {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) {I : Ideal R} (h : Crossing I) :
    Crossing (I.map (e : R →+* S)) := by
  obtain ⟨ι, hι, z, hz, hm, hd, n, i, hi, hI⟩ := h
  refine ⟨ι, hι, e ∘ z, e.injective.comp hz, ?_, e.ringKrullDim.symm.trans hd,
    n, i, hi, ?_⟩
  · rw [← IsLocalRing.map_ringEquiv_maximalIdeal e, hm, Ideal.map_span, Set.range_comp]
  · rw [hI, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun a : S ↦ Ideal.span {a}) (e.map_prod (fun j ↦ z (i j)) _)

/-- The reduced inverse boundary on an open subscheme is simple normal crossings if the
ambient reduced boundary is simple normal crossings. -/
theorem snc_inverse_open {A B : Scheme.{0}} (j : A ⟶ B) [IsOpenImmersion j] {E : Set B}
    (h : HasSimpleNormalCrossings (.vanishingIdeal (.closure E))) :
    HasSimpleNormalCrossings (.vanishingIdeal (.closure (j ⁻¹' E))) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure E)
  have hsupport : (I.comap j).support = .closure (j ⁻¹' E) := by
    apply SetLike.coe_injective
    rw [Scheme.IdealSheafData.support_comap]
    change j ⁻¹' (I.support : Set B) = closure (j ⁻¹' E)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact j.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage j.continuous E
  have hrad : (I.comap j).radical = I.comap j := by
    apply Scheme.IdealSheafData.ext
    funext U
    rw [Scheme.IdealSheafData.radical_ideal,
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    apply Ideal.IsRadical.radical
    apply Ideal.IsRadical.comap
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  intro x
  rw [← hsupport, Scheme.IdealSheafData.vanishingIdeal_support, hrad, idealAt_comap]
  exact crossing_map_equiv (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv (h (j x))

private lemma snc_boundary_component [CharZero K] [Algebra K L] [Algebra.IsAlgebraic K L]
    {π : V ⟶ Spec (.of K)} [IsLocallyNoetherian V] {π' : P ⟶ Spec (.of L)}
    {q : P ⟶ V} (sq : IsPullback q π' π (Spec.algebraMap K L)) (U : P.Opens) {E : Set V}
    (hE : IsClosed E) (hs : HasSimpleNormalCrossings (.vanishingIdeal (.closure E))) :
    HasSimpleNormalCrossings (.vanishingIdeal (.closure ((U.ι ≫ q) ⁻¹' E))) := by
  change HasSimpleNormalCrossings (.vanishingIdeal (.closure (U.ι ⁻¹' (q ⁻¹' E))))
  exact snc_inverse_open U.ι (snc_boundary_algebraic sq hE hs)

/-- A component of a base-changed resolution gives a tested geometric subvariety.
Its smooth projective source maps birationally to its image, which lies over the whole
original subvariety. The inverse boundary is the pullback of the original inverse boundary. -/
theorem exists_tested_component [Algebra K L] [Algebra.IsAlgebraic K L]
    {π : X ⟶ Spec (.of K)} [IsProper π] {π' : X' ⟶ Spec (.of L)} {qX : X' ⟶ X}
    (sq : IsPullback qX π' π (Spec.algebraMap K L)) {D : Set X} (hD : IsClosed D)
    [CharZero K] [Nontrivial Y] (i : Y ⟶ X) [IsClosedImmersion i]
    (hi : i ⁻¹' (qX '' exceptionalUnion π' (qX ⁻¹' D)) ≠ Set.univ)
    {f : V ⟶ Y} (hf : Resolution (i ≫ π) (i ⁻¹' D) f)
    {q : P ⟶ V} {g : P ⟶ X'} (sq' : IsPullback q g (f ≫ i) qX) :
    ∃ U : P.Opens, IsClosedImmersion U.ι ∧ Surjective (U.ι ≫ q) ∧ IsIntegral U ∧
      let l := U.ι ≫ g
      Tested π' (qX ⁻¹' D) l.imageι ∧
        Resolution (l.imageι ≫ π') (l.imageι ⁻¹' (qX ⁻¹' D)) l.toImage ∧
        qX '' Set.range l.imageι = Set.range i ∧
        l.toImage ⁻¹' (l.imageι ⁻¹' (qX ⁻¹' D)) = (U.ι ≫ q) ⁻¹' (f ⁻¹' (i ⁻¹' D)) := by
  obtain ⟨hV, hs, hp, hb, hsnc⟩ := hf
  have hp' := (Comparison.projective_iff _).mp hp
  have hproper : IsProper (f ≫ i ≫ π) :=
    AbcDConjecture.AlgebraicGeometry.IsProjective.isProper _
  have : IsProper f := IsProper.of_comp f (i ≫ π)
  have : Surjective f := surjective_of_proper_birat hb
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (f ≫ i ≫ π)
  have : IsProper g := MorphismProperty.of_isPullback (P := @IsProper) sq' inferInstance
  have pb := sq'.paste_vert sq
  rw [Category.assoc] at pb
  have : Smooth (g ≫ π') := MorphismProperty.of_isPullback (P := @Smooth) pb hs
  obtain ⟨U, hU, hq, hInt⟩ := exists_component_geom pb
  let l := U.ι ≫ g
  have hl : IsProper l := inferInstanceAs (IsProper (U.ι ≫ g))
  have hcomp : l ≫ qX = (U.ι ≫ q) ≫ f ≫ i := by
    simp only [l, Category.assoc, sq'.w]
  have hproj : qX '' Set.range l.imageι = Set.range i := by
    rw [range_imageι_of_proper l, ← Set.range_comp]
    change Set.range (l ≫ qX) = Set.range i
    rw [hcomp, ← Category.assoc]
    exact range_eq_range_of_surjective _ _ ((U.ι ≫ q) ≫ f) rfl
  have hI := integral_image_of_proper l
  have hdim : 0 < topologicalKrullDim l.image :=
    (nontrivial_iff_topologicalKrullDim_pos _).mp (by
      obtain ⟨y, z, hyz⟩ := exists_pair_ne Y
      have hy : i y ∈ qX '' Set.range l.imageι := hproj.symm ▸ Set.mem_range_self y
      have hz : i z ∈ qX '' Set.range l.imageι := hproj.symm ▸ Set.mem_range_self z
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hy
      obtain ⟨_, ⟨b, rfl⟩, hb'⟩ := hz
      exact ⟨a, b, fun e ↦ hyz (i.isClosedEmbedding.injective (ha.symm.trans (e ▸ hb')))⟩)
  have htest : Tested π' (qX ⁻¹' D) l.imageι := by
    refine ⟨⟨hI, inferInstance, hdim⟩, ?_⟩
    intro hall
    apply hi
    refine Set.eq_univ_of_forall fun y ↦ ?_
    have hy : i y ∈ qX '' Set.range l.imageι := hproj.symm ▸ Set.mem_range_self y
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hy
    have hm : a ∈ l.imageι ⁻¹' exceptionalUnion π' (qX ⁻¹' D) := hall.symm ▸ Set.mem_univ a
    exact ⟨_, hm, ha⟩
  have hD' : l.toImage ⁻¹' (l.imageι ⁻¹' (qX ⁻¹' D)) = (U.ι ≫ q) ⁻¹' (f ⁻¹' (i ⁻¹' D)) := by
    change ((l.toImage ≫ l.imageι) ≫ qX) ⁻¹' D = ((U.ι ≫ q) ≫ f ≫ i) ⁻¹' D
    rw [l.toImage_imageι, hcomp]
  have hs' : l.toImage ≫ l.imageι ≫ π' = U.ι ≫ g ≫ π' := by
    rw [← Category.assoc, l.toImage_imageι, Category.assoc]
  refine ⟨U, hU, hq, hInt, htest, ⟨hInt, ?_, ?_, birat_component_toImage sq' hb U.ι, ?_⟩,
    hproj, hD'⟩
  · rw [hs']; infer_instance
  · have := AbcDConjecture.AlgebraicGeometry.IsProjective.of_isPullback pb hp'
    rw [hs']
    exact (Comparison.projective_iff _).mpr
      (AbcDConjecture.AlgebraicGeometry.IsProjective.comp_isClosedImmersion U.ι (g ≫ π'))
  · rw [hD']
    exact snc_boundary_component pb U ((hD.preimage i.continuous).preimage f.continuous) hsnc

end AbcDConjecture.Vojta.Geometry.OpenHeight
