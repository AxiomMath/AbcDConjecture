/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.ChartDefs
public import AbcDConjecture.Geometry.Plane.Surface
public import AbcDConjecture.Vojta.Statements
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Order.KrullDimension
import Mathlib.Order.RelSeries
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Sober

/-! # Function fields, coordinates and closed subvarieties of a signed surface -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace
open scoped BigOperators

namespace AbcDConjecture.Plane

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A proper closed subspace of a finite-dimensional irreducible space has strictly smaller
Krull dimension: every chain in it extends by the ambient space. -/
theorem dim_lt_of_proper_closed {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [IrreducibleSpace X] {i : Y → X} (hi : Topology.IsClosedEmbedding i)
    (hproper : Set.range i ≠ Set.univ) {d : ℕ} (hX : topologicalKrullDim X = d) :
    topologicalKrullDim Y < d := by
  apply Order.krullDim_lt_coe_iff.mpr
  intro l
  let m := l.map _ (IrreducibleCloseds.map_strictMono_of_isInducing hi.isInducing)
  let t : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hlast : m.last < t := by
    change (l.map _ _).last < t
    rw [LTSeries.last_map]
    apply lt_of_le_of_ne (Set.subset_univ _)
    intro h
    apply hproper
    have hr : (IrreducibleCloseds.map i hi.continuous l.last : Set X) ⊆ Set.range i :=
      closure_minimal (Set.image_subset_range i _) hi.isClosed_range
    rw [h] at hr
    exact Set.eq_univ_of_forall (fun x ↦ hr (Set.mem_univ x))
  have hlen := Order.LTSeries.length_le_krullDim (m.snoc t hlast)
  change _ ≤ topologicalKrullDim X at hlen
  rw [hX, RelSeries.snoc_length] at hlen
  exact Nat.lt_of_succ_le (by exact_mod_cast hlen)

/-- Containment of closed images of the same finite dimension is equality if the larger
image is irreducible. In particular, a closed curve contained in a line is the whole line. -/
theorem range_eq_of_closed_of_dim_eq {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [IrreducibleSpace Z] {i : Y → X} {l : Z → X}
    (hi : Topology.IsClosedEmbedding i) (hl : Topology.IsClosedEmbedding l)
    {d : ℕ} (hY : topologicalKrullDim Y = d) (hZ : topologicalKrullDim Z = d)
    (hs : Set.range i ⊆ Set.range l) : Set.range i = Set.range l := by
  let ei := hi.isEmbedding.toHomeomorph
  let el := hl.isEmbedding.toHomeomorph
  have : IrreducibleSpace (Set.range l) := el.surjective.irreducibleSpace el.continuous
  have hι : Topology.IsClosedEmbedding (Set.inclusion hs) := .inclusion hs
    (hi.isClosed_range.preimage continuous_subtype_val)
  by_contra hn
  have hp : Set.range (Set.inclusion hs) ≠ Set.univ :=
    fun he ↦ hn (Set.eq_of_inclusion_surjective (Set.range_eq_univ.mp he))
  have hlt := dim_lt_of_proper_closed hι hp
    ((el.isHomeomorph.topologicalKrullDim_eq _).symm.trans hZ)
  rw [← ei.isHomeomorph.topologicalKrullDim_eq _, hY] at hlt
  exact lt_irrefl _ hlt

/-- The generic stalk map to the base field is obtained by taking the germ of global constants. -/
theorem generic_to_base {K : Type} [Field K] {Y : Scheme.{0}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of K)) :
    let _ : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
    let _ := ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ Y.germToFunctionField ⊤).hom.toAlgebra
    Y.fromSpecStalk (genericPoint Y) ≫ π = Spec.algebraMap K (Y.functionField : Type) := by
  dsimp only
  let _ : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  change _ = Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ Y.germToFunctionField ⊤)
  rw [Spec.map_comp, Spec.map_comp, ← Y.fromSpecStalk_toSpecΓ_assoc]
  simp only [Category.assoc, ← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- Restriction to an affine chart expresses the function-field map as a quotient of the
chart ring followed by the map to the fraction field of the restricted curve. -/
private theorem generic_chart_factor {Y X : Scheme.{0}} [IsIntegral Y] (i : Y ⟶ X)
    [IsClosedImmersion i] {R : CommRingCat.{0}} (c : Spec R ⟶ X) [IsOpenImmersion c]
    (μ : R ⟶ Y.functionField)
    (hμ : Y.fromSpecStalk (genericPoint Y) ≫ i = Spec.map μ ≫ c) :
    ∃ (V : Y.Opens) (_hV : IsAffineOpen V) (hv : Nonempty V) (b : R ⟶ Γ(Y, V)),
      Function.Surjective b ∧ μ = b ≫ @Scheme.germToFunctionField Y _ V hv := by
  let U := c.opensRange
  let V := i ⁻¹ᵁ U
  have hU : IsAffineOpen U := isAffineOpen_opensRange c
  have hV : IsAffineOpen V := hU.preimage i
  have hv : genericPoint Y ∈ V := by
    change i (genericPoint Y) ∈ Set.range c
    refine ⟨Spec.map μ (IsLocalRing.closedPoint Y.functionField), ?_⟩
    have h := congrArg (fun f : Spec Y.functionField ⟶ X ↦
      f (IsLocalRing.closedPoint Y.functionField)) hμ
    change i (Y.fromSpecStalk (genericPoint Y) (IsLocalRing.closedPoint _)) = _ at h
    rw [Scheme.fromSpecStalk_closedPoint] at h
    exact h.symm
  let _ : Nonempty V := ⟨⟨genericPoint Y, hv⟩⟩
  let β : Γ(X, U) ⟶ R := Spec.preimage (c.isoOpensRange.hom ≫ hU.isoSpec.hom)
  have hβ : Spec.map β = c.isoOpensRange.hom ≫ hU.isoSpec.hom := Spec.map_preimage _
  have hβ' : Spec.map β ≫ hU.fromSpec = c := by
    rw [hβ, Category.assoc, hU.isoSpec_hom_fromSpec, Scheme.Hom.isoOpensRange_hom_ι]
  let _ : IsIso (Spec.map β) := hβ ▸ inferInstanceAs (IsIso (_ ≫ hU.isoSpec.hom))
  let _ : IsIso β := by
    let η := RingEquiv.ofBijective β.hom (isIso_SpecMap_iff.mp inferInstance)
    change IsIso η.toCommRingCatIso.hom
    infer_instance
  let b : R ⟶ Γ(Y, V) := inv β ≫ i.app U
  refine ⟨V, hV, inferInstance, b, (i.app_surjective U hU).comp ?_, ?_⟩
  · exact (ConcreteCategory.bijective_of_isIso (inv β)).surjective
  · have hbc : Spec.map b ≫ c = hV.fromSpec ≫ i := by
      dsimp only [b]
      rw [← hβ', Spec.map_comp, Category.assoc, Spec.map_inv, IsIso.inv_hom_id_assoc]
      apply (cancel_epi hV.isoSpec.hom).mp
      rw [hV.isoSpec_hom_fromSpec_assoc, hV.isoSpec_hom, Scheme.Opens.toSpecΓ_naturality_assoc]
      rw [← hU.isoSpec_hom, hU.isoSpec_hom_fromSpec, morphismRestrict_ι]
    have hh : Spec.map (Y.germToFunctionField V) ≫ hV.fromSpec =
        Y.fromSpecStalk (genericPoint Y) := hV.fromSpecStalk_eq_fromSpecStalk hv
    apply Spec.map_injective
    apply (cancel_mono c).mp
    rw [Spec.map_comp, Category.assoc, hbc, ← Category.assoc, hh, hμ]

/-- A chart lift of the generic point of a closed subvariety generates its function field
by the standard ratio coordinates. -/
theorem generic_ratios_generate {K : Type} [Field K] {Y : Scheme.{0}} [IsIntegral Y]
    [Algebra K (Y.functionField : Type)] {n : ℕ} {a : Fin 4 → Kˣ} {j : Fin 4}
    (i : Y ⟶ signedSurface n a) [IsClosedImmersion i]
    (c : ChartPresentation n a j) (h : SurfaceChartRing n a j →ₐ[K] Y.functionField)
    (hgen : Y.fromSpecStalk (genericPoint Y) ≫ i = Spec.map (CommRingCat.ofHom h.toRingHom) ≫ c.ι)
    (v : Fin 4 → Y.functionField)
    (hcoords : ∀ r : {r : Fin 4 // r ≠ j}, h (Ideal.Quotient.mk _ (X r)) = v r / v j) :
    IntermediateField.adjoin K (Set.range fun r ↦ v r / v j) = ⊤ := by
  let _ : IsOpenImmersion c.ι := by
    unfold ChartPresentation.ι
    let _ : IsIso (CommRingCat.ofHom c.equiv.toRingHom) := by
      change IsIso c.equiv.toCommRingCatIso.hom
      infer_instance
    exact @IsOpenImmersion.comp _ _ _ _ _ inferInstance
      (Proj.instIsOpenImmersionAwayι _ _ _ _)
  obtain ⟨U, hU, hne, b, hb, hfactor⟩ :=
    generic_chart_factor i c.ι (CommRingCat.ofHom h.toRingHom) hgen
  let _ : Nonempty U := hne
  let _ := functionField_isFractionRing_of_isAffineOpen Y U hU
  let E := IntermediateField.adjoin K (Set.range fun r ↦ v r / v j)
  have hmem (r : SurfaceChartRing n a j) : h r ∈ E := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction p using MvPolynomial.induction_on with
    | C d => exact (h.commutes d).symm ▸ E.algebraMap_mem d
    | add p q hp hq => simpa only [map_add] using E.add_mem hp hq
    | mul_X p r hp =>
        simpa only [map_mul] using E.mul_mem hp (by
          rw [hcoords]
          exact IntermediateField.subset_adjoin K _ ⟨r, rfl⟩)
  have hB (s : Γ(Y, U)) : algebraMap Γ(Y, U) Y.functionField s ∈ E := by
    obtain ⟨r, rfl⟩ := hb s
    have hr := ConcreteCategory.congr_hom hfactor r
    exact hr ▸ hmem r
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := Γ(Y, U)) z
  exact E.div_mem (hB p) (hB q)

/-- Transport general type with empty boundary across an isomorphism of the source. -/
theorem generalType_comp_iso {K : Type} [Field K] {Y X : Scheme.{0}}
    (i : Y ⟶ X) [IsIso i] (π : X ⟶ Spec (.of K)) (h : Vojta.GeneralType π ∅) :
    Vojta.GeneralType (i ≫ π) ∅ := by
  obtain ⟨V, f, hres, hbig⟩ := h
  let g := f ≫ inv i
  have hg : g ≫ i ≫ π = f ≫ π := by simp [g]
  obtain ⟨hint, hsm, hpr, hbir, hsnc⟩ := hres
  have hbir' : Vojta.Birat g := by
    obtain ⟨U, j, hj, hjd, hjf, hjfd⟩ := hbir
    refine ⟨U, j, hj, hjd, ?_, ?_⟩
    · change IsOpenImmersion (j ≫ f ≫ inv i)
      rw [← Category.assoc]
      infer_instance
    · change IsDominant (j ≫ f ≫ inv i)
      rw [← Category.assoc]
      infer_instance
  refine ⟨V, g, ?_, ?_⟩
  · unfold Vojta.Resolution
    simpa only [hg, Set.preimage_empty] using
      (And.intro hint (And.intro hsm (And.intro hpr (And.intro hbir'
        (by simpa only [Set.preimage_empty] using hsnc)))))
  · simpa only [Vojta.logK, hg, Set.preimage_empty] using hbig

/-- A homogeneous equation defines a closed subset of the surface. -/
theorem isClosed_surfaceZeroLocus {K : Type} [Field K] {n : ℕ} {a : Fin 4 → Kˣ}
    (f : MvPolynomial (Fin 4) K) : IsClosed (surfaceZeroLocus n a f) :=
  (ProjectiveSpectrum.isClosed_zeroLocus (projectiveGrading K) {f}).preimage
    (signedSurfaceι n a).continuous

end AbcDConjecture.Plane
