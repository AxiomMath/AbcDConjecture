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
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import AbcDConjecture.Transcendence.Geo.Smooth.Regular
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.Topology.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober

/-!
# Geometric components for the open height bound
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

namespace AbcDConjecture.Vojta.Geometry.OpenHeight

variable {X X' V V' : Scheme.{0}}

private theorem isRegularLocalRing_stalk_of_etale {S T : Scheme.{0}} (g : S ⟶ T)
    [Etale g] [IsLocallyNoetherian S] (x : S)
    [IsRegularLocalRing (T.presheaf.stalk (g x))] :
    IsRegularLocalRing (S.presheaf.stalk x) := by
  let R := T.presheaf.stalk (g x)
  let A := S.presheaf.stalk x
  let : Algebra R A := (g.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap R A) := inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  have : Module.Flat R A := RingHom.flat_algebraMap_iff.mp (Flat.stalkMap g x)
  have : Algebra.EssFiniteType R A :=
    RingHom.essFiniteType_algebraMap.mp (LocallyOfFiniteType.stalkMap g x)
  have : Algebra.FormallyUnramified R A :=
    RingHom.formallyUnramified_algebraMap.mp (FormallyUnramified.stalkMap g x)
  have hmap : (IsLocalRing.maximalIdeal R).map (algebraMap R A) = IsLocalRing.maximalIdeal A :=
    Algebra.FormallyUnramified.map_maximalIdeal
  have : IsRegularLocalRing (A ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R A)) := by
    rw [hmap]
    exact inferInstanceAs (IsRegularLocalRing (IsLocalRing.ResidueField A))
  exact AbcDConjecture.IsRegularLocalRing.ascend R A

private theorem isDomain_stalk_of_smooth {L : Type} [Field L]
    {S : Scheme.{0}} (π : S ⟶ Spec (.of L)) [Smooth π] (x : S) :
    IsDomain (S.presheaf.stalk x) := by
  obtain ⟨U, _, W, hW, hx, hle, h⟩ := Smooth.exists_isStandardSmooth π x
  have hU : U = ⊤ := by
    apply top_unique
    intro y _
    rw [Subsingleton.elim y (π x)]
    exact hle hx
  subst U
  -- A standard-smooth chart is étale over a polynomial ring, whose stalks are regular.
  obtain ⟨n, g, _, hg⟩ := h.exists_etale_mvPolynomial
  let A := MvPolynomial (Fin n) Γ(Spec (CommRingCat.of L), ⊤)
  have : IsRegularRing Γ(Spec (CommRingCat.of L), ⊤) :=
    IsRegularRing.of_ringEquiv (Scheme.ΓSpecIso (.of L)).symm.commRingCatIsoToRingEquiv
  have : IsRegularRing A := inferInstanceAs (IsRegularRing (MvPolynomial (Fin n) _))
  let p := Spec.map (CommRingCat.ofHom g)
  have hp : Etale p := Etale.iff_flat_and_formallyUnramified.mpr
    ⟨Flat.SpecMap_iff.mpr (RingHom.Etale.iff_flat_and_formallyUnramified.mp hg).1,
      (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mpr hg.formallyUnramified,
      (LocallyOfFinitePresentation.SpecMap_iff _).mpr hg.finitePresentation⟩
  have : IsLocallyNoetherian (Spec (.of A)) := inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian p
  let w : Spec Γ(S, W) := hW.primeIdealOf ⟨x, hx⟩
  let z : PrimeSpectrum A := p w
  have : z.asIdeal.IsPrime := z.isPrime
  have : IsRegularLocalRing ((Spec (.of A)).presheaf.stalk z) :=
    IsRegularLocalRing.of_ringEquiv (Spec.stalkIso (.of A) z).symm.commRingCatIsoToRingEquiv
  have := isRegularLocalRing_stalk_of_etale p w
  have : IsIso (hW.fromSpec.stalkMap w) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp hW.isOpenImmersion_fromSpec).2 w
  have hreg' : IsRegularLocalRing (S.presheaf.stalk (hW.fromSpec w)) :=
    IsRegularLocalRing.of_ringEquiv (asIso (hW.fromSpec.stalkMap w)).symm.commRingCatIsoToRingEquiv
  have hwx : hW.fromSpec w = x := hW.fromSpec_primeIdealOf ⟨x, hx⟩
  have : IsRegularLocalRing (S.presheaf.stalk x) := by rwa [hwx] at hreg'
  exact AbcDConjecture.IsRegularLocalRing.isDomain _

private theorem component_eq_of_mem {S : Scheme.{0}} {x : S}
    [IsDomain (S.presheaf.stalk x)] {Z W : Set S}
    (hZ : Z ∈ irreducibleComponents S) (hW : W ∈ irreducibleComponents S)
    (hxZ : x ∈ Z) (hxW : x ∈ W) : Z = W := by
  -- The generic points of both components generalize `x` and lie in this irreducible image.
  have hR : IsIrreducible (Set.range (S.fromSpecStalk x)) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _
      (S.fromSpecStalk x).continuous.continuousOn
  obtain ⟨T, hT, hRT⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hR
  have eqT (B : Set S) (hB : B ∈ irreducibleComponents S) (hxB : x ∈ B) : B = T := by
    have hη : IsGenericPoint (genericPoints.ofComponent ⟨B, hB⟩).val B :=
      genericPoints.isGenericPoint_ofComponent ⟨B, hB⟩
    have hηx := (isGenericPoint_iff_specializes.mp hη x).mpr hxB
    have hm : (genericPoints.ofComponent ⟨B, hB⟩).val ∈ Set.range (S.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact hηx
    have hBT : B ⊆ T := by
      rw [← hη.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (hRT hm))
        (isClosed_of_mem_irreducibleComponents _ hT)
    exact (hB.2 hT.1 hBT).antisymm' hBT
  exact (eqT Z hZ hxZ).trans (eqT W hW hxW).symm

private theorem isOpen_component_of_domain_stalks {S : Scheme.{0}} [IsLocallyNoetherian S]
    (hd : ∀ x : S, IsDomain (S.presheaf.stalk x)) {Z : Set S}
    (hZ : Z ∈ irreducibleComponents S) : IsOpen Z := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  obtain ⟨R, j, _, y, rfl⟩ := S.exists_Spec_apply_eq x
  have := isLocallyNoetherian_of_isOpenImmersion j
  have := isLocallyNoetherian_Spec.mp (show IsLocallyNoetherian (Spec R) from inferInstance)
  -- On a noetherian affine chart only finitely many components need to be removed.
  let B : Set (Set (Spec R)) := {W | W ∈ irreducibleComponents (Spec R) ∧ Disjoint (j '' W) Z}
  have hB : IsClosed (⋃₀ B) :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset
      (fun _ h ↦ h.1 : B ⊆ irreducibleComponents (Spec R))).isClosed_sUnion
        (fun W hW ↦ isClosed_of_mem_irreducibleComponents W hW.1)
  refine Filter.mem_of_superset
    (IsOpen.mem_nhds (j.isOpenEmbedding.isOpenMap _ hB.isOpen_compl) ?_) ?_
  · refine ⟨y, ?_, rfl⟩
    rintro ⟨W, hW, hy⟩
    exact Set.disjoint_left.mp hW.2 ⟨y, hy, rfl⟩ hx
  · rintro _ ⟨a, ha, rfl⟩
    let W := irreducibleComponent a
    have hW := irreducibleComponent_mem_irreducibleComponents a
    have haW : a ∈ W := mem_irreducibleComponent
    obtain ⟨T, hT, hWT⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
      (hW.1.image j j.continuous.continuousOn)
    have hnot : ¬ Disjoint (j '' W) Z := fun h ↦ ha ⟨W, ⟨hW, h⟩, haW⟩
    obtain ⟨b, hb, hbZ⟩ := Set.not_disjoint_iff.mp hnot
    have := hd b
    exact (component_eq_of_mem hT hZ (hWT hb) hbZ) ▸ hWT ⟨a, haW, rfl⟩

/-- A smooth scheme over a field that maps onto an irreducible scheme by a universally
closed map has a clopen integral component that still maps onto the target. -/
theorem exists_component {L : Type} [Field L] [IrreducibleSpace V]
    (π : V' ⟶ Spec (.of L)) [Smooth π]
    (q : V' ⟶ V) [Surjective q] [UniversallyClosed q] :
    ∃ U : V'.Opens, IsClosedImmersion U.ι ∧ Surjective (U.ι ≫ q) ∧ IsIntegral U := by
  obtain ⟨x, hx⟩ := q.surjective (genericPoint V)
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have hd := isDomain_stalk_of_smooth π
  let U : V'.Opens := ⟨irreducibleComponent x,
    isOpen_component_of_domain_stalks hd (irreducibleComponent_mem_irreducibleComponents x)⟩
  have hc : IsClosedImmersion U.ι :=
    .of_isPreimmersion _ (U.range_ι.symm ▸ isClosed_irreducibleComponent)
  refine ⟨U, hc, ⟨?_⟩, ?_⟩
  · have hclosed := (U.ι ≫ q).isClosedMap.isClosed_range
    have e := (genericPoint_spec V).mem_closed_set_iff hclosed
    exact fun v ↦ e.mp ⟨⟨x, mem_irreducibleComponent⟩, hx⟩ (Set.mem_univ v)
  · have : IrreducibleSpace U :=
      isIrreducible_iff_irreducibleSpace.mp isIrreducible_irreducibleComponent
    have : AlgebraicGeometry.IsReduced V' := @isReduced_of_isReduced_stalk V' fun x ↦
      letI := hd x
      inferInstance
    exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- After an algebraic field extension, there is a clopen integral component of the
base-changed smooth scheme that maps onto the original irreducible scheme. -/
theorem exists_component_geom {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IrreducibleSpace V]
    {π : V ⟶ Spec (.of K)} [Smooth π] {π' : V' ⟶ Spec (.of L)}
    {q : V' ⟶ V} (h : IsPullback q π' π (Spec.algebraMap K L)) :
    ∃ U : V'.Opens, IsClosedImmersion U.ι ∧ Surjective (U.ι ≫ q) ∧ IsIntegral U := by
  have : IsIntegralHom (Spec.algebraMap K L) :=
    IsIntegralHom.SpecMap_iff.mpr fun _ ↦ Algebra.IsIntegral.isIntegral _
  have : Surjective (Spec.algebraMap K L) :=
    ⟨fun x ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ x⟩⟩
  have := MorphismProperty.of_isPullback (P := @Surjective) h.flip inferInstance
  have := MorphismProperty.of_isPullback (P := @UniversallyClosed) h.flip inferInstance
  have := MorphismProperty.of_isPullback (P := @Smooth) h inferInstance
  exact exists_component π' q

private theorem birat_toImage {U : Scheme.{0}} (f : V ⟶ X) (j : U ⟶ V)
    [AlgebraicGeometry.IsReduced V] [QuasiCompact f] [IsOpenImmersion j] [IsDominant j]
    [QuasiCompact j] [IsImmersion (j ≫ f)] : Birat f.toImage := by
  have : AlgebraicGeometry.IsReduced f.image := by
    apply (IsReduced.iff_of_openCover _ f.ker.subschemeCover.openCover).mpr
    intro A
    apply (affine_isReduced_iff _).mpr
    apply (Ideal.isRadical_iff_quotient_reduced _).mp
    change (f.ker.ideal (show X.affineOpens from A)).IsRadical
    rw [f.ker_apply]
    exact Ideal.IsRadical.comap _ Ideal.isRadical_bot
  let g := j ≫ f.toImage
  have hg : IsImmersion g := by
    apply (IsImmersion.comp_iff _ f.imageι).mp
    change IsImmersion ((j ≫ f.toImage) ≫ f.imageι)
    simpa only [Category.assoc, Scheme.Hom.toImage_imageι] using ‹IsImmersion (j ≫ f)›
  have : IsDominant g := inferInstanceAs (IsDominant (j ≫ f.toImage))
  have : QuasiCompact g := inferInstanceAs (QuasiCompact (j ≫ f.toImage))
  have : Surjective g.imageι := ⟨fun y ↦ by
    have hr := g.imageι.isClosedMap.isClosed_range
    have hsub : Set.range g ⊆ Set.range g.imageι := by
      rintro _ ⟨x, rfl⟩
      exact ⟨g.toImage x, by rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]⟩
    exact (g.denseRange.closure_eq ▸ closure_minimal hsub hr) (Set.mem_univ y)⟩
  have : IsIso g.imageι := isIso_of_isClosedImmersion_of_surjective _
  have : IsOpenImmersion g := by
    rw [← g.toImage_imageι]
    infer_instance
  exact ⟨U, j, inferInstance, inferInstance, this, inferInstance⟩

/-- A dominating integral component of the base change of a birational morphism followed
by a closed immersion is birational onto its scheme-theoretic image. -/
theorem birat_component_toImage
    {Y C : Scheme.{0}} {f : V ⟶ Y} {i : Y ⟶ X}
    {q : V' ⟶ V} {qX : X' ⟶ X} {f' : V' ⟶ X'} (h : IsPullback q f' (f ≫ i) qX)
    (hf : Birat f) [IsClosedImmersion i] [Nonempty V] [IsLocallyNoetherian V]
    (c : C ⟶ V') [IsClosedImmersion c] [Surjective (c ≫ q)] [IsIntegral C]
    [QuasiCompact f'] : Birat (c ≫ f').toImage := by
  obtain ⟨U, j, _, _, _, _⟩ := hf
  have : IsImmersion (j ≫ f ≫ i) := by rw [← Category.assoc]; infer_instance
  have h₁ := IsPullback.of_hasPullback j q
  have := MorphismProperty.of_isPullback (P := @IsImmersion) (h₁.paste_vert h) inferInstance
  let j' := pullback.snd j q
  have : IsImmersion (pullback.snd j' c ≫ c ≫ f') := by
    rw [← pullback.condition_assoc]
    infer_instance
  have h₂ := (IsPullback.of_hasPullback j' c).paste_horiz h₁
  have := MorphismProperty.of_isPullback (P := @Surjective) h₂.flip inferInstance
  have : Nonempty U := j.denseRange.nonempty
  have := (pullback.fst j' c ≫ pullback.fst j q).denseRange.nonempty
  have : IsDominant (pullback.snd j' c) :=
    ⟨(pullback.snd j' c).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  exact birat_toImage _ (pullback.snd j' c)

end AbcDConjecture.Vojta.Geometry.OpenHeight
