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
public import AbcDConjecture.Vojta.Statements
public import Mathlib.Data.Nat.Choose.Basic
public import AbcDConjecture.Arithmetic.Relation
public import AbcDConjecture.Geometry.LogDet.SchemeData
import AbcDConjecture.Geometry.Coordinate
import AbcDConjecture.Geometry.Determinant
import AbcDConjecture.Geometry.Threshold.ChartRing
import AbcDConjecture.Geometry.Threshold.ChartedSections
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Geometry.Threshold.PositiveTwist
import AbcDConjecture.Geometry.Threshold.ReferenceCharts
import AbcDConjecture.Vojta.Comparison.LineBundle
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Comparison.RawSections
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalRealization
import AbcDConjecture.Vojta.Comparison.SheafIsomorphism
import AbcDConjecture.Vojta.Comparison.Volume
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Proj.Line
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Group.Units.Hom
import all AbcDConjecture.Vojta.Statements
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.Data.Finset.Card
import AbcDConjecture.Transcendence.Shared.AffineDimension
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.Sober

/-! # Testing the determinant on an arbitrary resolution -/

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open scoped BigOperators

noncomputable section

namespace AbcDConjecture.Threshold

open scoped LogDet

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev baseOn {k : Type} [Field k] {X : Scheme.{0}} (π : X ⟶ Spec (.of k)) :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop

private abbrev baseAtGeneric {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (.of k)) : CommRingCat.of k ⟶ X.functionField :=
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  baseOn π ≫ X.germToFunctionField ⊤

private theorem affine_trdeg {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π] (U : X.Opens) (hU : IsAffineOpen U)
    [Nonempty U] :
    letI := (baseAtGeneric π).hom.toAlgebra
    ringKrullDim Γ(X, U) = (Algebra.trdeg k X.functionField).toENat ∧
      Algebra.trdeg k X.functionField < Cardinal.aleph0 := by
  let := (baseAtGeneric π).hom.toAlgebra
  let a : CommRingCat.of k ⟶ Γ(X, U) :=
    (Scheme.ΓSpecIso (.of k)).inv ≫ π.appLE ⊤ U le_top
  let := a.hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) :=
    (RingHom.FiniteType.comp (π.finiteType_appLE (isAffineOpen_top _) hU le_top)
      (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (.of k)).inv).surjective))
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have : IsScalarTower k Γ(X, U) X.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    change (baseAtGeneric π).hom = (a ≫ X.germToFunctionField U).hom
    congr 1
    dsimp only [a, baseAtGeneric, baseOn, Scheme.Hom.appLE]
    simp only [Category.assoc]
    congr 2
    exact (X.presheaf.germ_res (homOfLE le_top) (genericPoint X) _).symm
  have : Algebra.IsAlgebraic Γ(X, U) X.functionField :=
    IsLocalization.isAlgebraic X.functionField (nonZeroDivisors Γ(X, U))
  have hf : Algebra.trdeg k X.functionField = Algebra.trdeg k Γ(X, U) := by
    simpa [trdeg_eq_zero (R := Γ(X, U))] using (lift_trdeg_add_eq k Γ(X, U) X.functionField).symm
  rw [hf, Algebra.FiniteType.ringKrullDim_eq_trdeg k]
  exact ⟨rfl, trdeg_lt_aleph0_of_finiteType⟩

private theorem affine_dim {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) :
    topologicalKrullDim U = ringKrullDim Γ(X, U) := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact hU.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _

private theorem exists_affineOpen {X : Scheme.{0}} (x : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨U, hU, hxU⟩

attribute [local instance] specializationOrder in
private theorem scheme_dim_trdeg {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π] :
    letI := (baseAtGeneric π).hom.toAlgebra
    ∃ d : ℕ, topologicalKrullDim X = d ∧ Algebra.trdeg k X.functionField = d := by
  let := (baseAtGeneric π).hom.toAlgebra
  obtain ⟨U, hU, hpU⟩ := exists_affineOpen (genericPoint X)
  let : Nonempty U := ⟨⟨_, hpU⟩⟩
  have h := affine_trdeg π U hU
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp h.2
  refine ⟨d, le_antisymm ?_ ?_, hd⟩
  · rw [topologicalKrullDim,
      ← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)).symm,
      Order.krullDim_eq_iSup_coheight]
    apply iSup_le
    intro x
    obtain ⟨W, hW, hxW⟩ := exists_affineOpen x
    let : Nonempty W := ⟨⟨x, hxW⟩⟩
    let y : W.toScheme := ⟨x, hxW⟩
    change ((Order.coheight (W.ι y) : ℕ∞) : WithBot ℕ∞) ≤ _
    rw [Topology.IsOpenEmbedding.coheight_eq W.ι W.ι.isOpenEmbedding]
    have hy := Order.coheight_le_krullDim y
    rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := W.toScheme)).symm,
      ← topologicalKrullDim] at hy
    change _ ≤ topologicalKrullDim W at hy
    rw [affine_dim hW, (affine_trdeg π W hW).1, hd] at hy
    simpa using hy
  · have hle := topologicalKrullDim_subspace_le X (U : Set X)
    change topologicalKrullDim U ≤ _ at hle
    rw [affine_dim hU, h.1, hd] at hle
    simpa using hle

private theorem birat_generic {Y V : Scheme.{0}} [IsIntegral Y] [IsIntegral V]
    {f : V ⟶ Y} (hf : Vojta.Birat f) :
    f (genericPoint V) = genericPoint Y ∧ IsIso (f.stalkMap (genericPoint V)) := by
  obtain ⟨W, j, hj, hj', hjf, hjf'⟩ := hf
  have hW : Nonempty W := by
    by_contra! h
    have hd : DenseRange j := (isDominant_iff j).mp hj'
    have he : Set.range j = ∅ := Set.range_eq_empty j
    have hm := hd (genericPoint V)
    rw [he, closure_empty] at hm
    exact hm
  let := isIntegral_of_isOpenImmersion j
  have hη := genericPoint_eq_of_isOpenImmersion j
  have hη' := genericPoint_eq_of_isOpenImmersion (j ≫ f)
  constructor
  · simpa [Scheme.Hom.comp_apply, hη] using hη'
  · have hcomp : IsIso (f.stalkMap (j (genericPoint W)) ≫ j.stalkMap (genericPoint W)) := by
      rw [← Scheme.Hom.stalkMap_comp]
      exact IsOpenImmersion.instIsIsoCommRingCatStalkMap (j ≫ f) _
    have hi := IsIso.of_isIso_comp_right (f.stalkMap (j (genericPoint W)))
      (j.stalkMap (genericPoint W))
    rw [← hη]
    exact hi

private theorem spec_baseAtGeneric {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (.of k)) : Spec.map (baseAtGeneric π) = X.fromSpecStalk (genericPoint X) ≫ π := by
  rw [baseAtGeneric, baseOn, Spec.map_comp, ← X.fromSpecStalk_toSpecΓ,
    Category.assoc, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

private theorem birat_trdeg {k : Type} [Field k] {Y V : Scheme.{0}} [IsIntegral Y] [IsIntegral V]
    (π : Y ⟶ Spec (.of k)) {f : V ⟶ Y} (hf : Vojta.Birat f) :
    letI := (baseAtGeneric π).hom.toAlgebra
    letI := (baseAtGeneric (f ≫ π)).hom.toAlgebra
    Algebra.trdeg k Y.functionField = Algebra.trdeg k V.functionField := by
  let := (baseAtGeneric π).hom.toAlgebra
  let := (baseAtGeneric (f ≫ π)).hom.toAlgebra
  obtain ⟨hη, hIso⟩ := birat_generic hf
  let e := (Y.presheaf.stalkCongr (.of_eq hη.symm)) ≪≫ asIso (f.stalkMap (genericPoint V))
  have he : baseAtGeneric π ≫ e.hom = baseAtGeneric (f ≫ π) := by
    apply Spec.map_injective
    have hs (a b : Y) (hab : a = b) :
        Spec.map (Y.presheaf.stalkCongr (.of_eq hab)).hom ≫ Y.fromSpecStalk a =
          Y.fromSpecStalk b := by subst b; simp
    dsimp only [e, Iso.trans_hom, asIso_hom]
    rw [Spec.map_comp, spec_baseAtGeneric, spec_baseAtGeneric, Spec.map_comp,
      Category.assoc, ← Category.assoc _ (Y.fromSpecStalk (genericPoint Y)), hs _ _ hη.symm,
      Scheme.SpecMap_stalkMap_fromSpecStalk_assoc]
  let e' : Y.functionField ≃ₐ[k] V.functionField :=
    { e.commRingCatIsoToRingEquiv with
      commutes' := fun c ↦ ConcreteCategory.congr_hom he c }
  exact e'.trdeg_eq

private theorem outside_locus_generic {Y P : Scheme.{0}} [IsIntegral Y] (i : Y ⟶ P)
    {D : Set P} (hD : IsClosed D) (hi : ¬ Set.range i ⊆ D) : i (genericPoint Y) ∉ D := by
  intro h
  apply hi
  rintro _ ⟨y, rfl⟩
  apply (hD.preimage i.continuous).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h)
  rw [genericPoint_spec Y]
  trivial

private theorem component_subset_boundary {k : Type} [Field k] {n : ℕ} (j : Fin (n + 1)) :
    ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) k) {zeroSumCoord k n j} ⊆
      coordinateBoundary k n := by
  intro p hj
  change p ∈ ProjectiveSpectrum.zeroLocus _ {∏ j : Fin (n + 1), zeroSumCoord k n j}
  rw [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hj ⊢
  exact Ideal.prod_mem p.asHomogeneousIdeal.toIdeal (Finset.mem_univ j) hj

private theorem coordinate_subsum_avoids {k : Type} [Field k] {n : ℕ}
    (p : ProjectiveSpectrum (homogeneousSubmodule (Fin n) k))
    (hp : (p : Proj (homogeneousSubmodule (Fin n) k)) ∉ coordinateBoundary k n ∪ subsumLocus k n)
    (I : Finset (Fin (n + 1))) (hne : I.Nonempty) (hI : I ⊂ Finset.univ) :
    p ∉ ProjectiveSpectrum.zeroLocus _ {∑ j ∈ I, zeroSumCoord k n j} := by
  classical
  have hD : p ∉ coordinateBoundary k n := fun h ↦ hp (Or.inl h)
  have hx (j : Fin (n + 1)) : p ∉ ProjectiveSpectrum.zeroLocus _ {zeroSumCoord k n j} :=
    fun hj ↦ hD (component_subset_boundary j hj)
  have hIn : I.card < n + 1 := by simpa using Finset.card_lt_card hI
  have h0 := Finset.card_pos.mpr hne
  by_cases h1 : I.card = 1
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
    simpa using hx j
  by_cases hn : I.card = n
  · have hC : Iᶜ.card = 1 := by simp [Finset.card_compl, hn]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hC
    have ht : ∑ i : Fin (n + 1), zeroSumCoord k n i = 0 := by
      simp [Fin.sum_univ_succ, zeroSumCoord]
    have e : ∑ i ∈ I, zeroSumCoord k n i = -zeroSumCoord k n j := by
      apply eq_neg_of_add_eq_zero_left
      simpa [hj, ht] using Finset.sum_add_sum_compl I (zeroSumCoord k n)
    rw [e]
    simp only [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hx ⊢
    exact fun he ↦ hx j ((p.asHomogeneousIdeal.toIdeal.neg_mem_iff).mp he)
  exact fun h ↦ hp (Or.inr ⟨I, by omega, by omega, h⟩)

open HomogeneousLocalization in
private def chartι (k : Type) [Field k] {n : ℕ} (b : Fin n) :=
  Proj.awayι (homogeneousSubmodule (Fin n) k) (X b)
    ((mem_homogeneousSubmodule 1 (X b)).mpr (isHomogeneous_X k b)) Nat.one_pos

local instance chartι_isOpenImmersion (k : Type) [Field k] {n : ℕ} (b : Fin n) :
    IsOpenImmersion (chartι k b) :=
  Proj.instIsOpenImmersionAwayι (homogeneousSubmodule (Fin n) k) _ _ _

open HomogeneousLocalization in
private noncomputable def chartStalkInv {k : Type} [Field k] {n : ℕ} (b : Fin n)
    (u : Spec (.of (Away (homogeneousSubmodule (Fin n) k) (X b)))) :
    (Spec (.of (Away (homogeneousSubmodule (Fin n) k) (X b)))).presheaf.stalk u ⟶
      (Proj (homogeneousSubmodule (Fin n) k)).presheaf.stalk (chartι k b u) := by
  have := chartι_isOpenImmersion k b
  exact inv ((chartι k b).stalkMap u)

private theorem spec_toStalk_comp (R K : CommRingCat.{0}) (u : PrimeSpectrum R)
    (t : (Spec R).presheaf.stalk u ⟶ K) :
    Spec.map (StructureSheaf.toStalk R u ≫ t) = Spec.map t ≫ (Spec R).fromSpecStalk u := by
  exact (Spec.map_comp (StructureSheaf.toStalk R u) t).trans
    (congrArg (Spec.map t ≫ ·) (Spec.fromSpecStalk_eq' (R := R) (x := u)).symm)

open HomogeneousLocalization in
private theorem chart_stalk_germ {k : Type} [Field k] {n : ℕ} (b : Fin n)
    (u : Spec (.of (Away (homogeneousSubmodule (Fin n) k) (X b))))
    (hb : chartι k b u ∈ (referenceChart k n b).val) :
    StructureSheaf.toStalk _ u ≫ chartStalkInv b u =
      Proj.awayToSection (homogeneousSubmodule (Fin n) k) (X b) ≫
        (Proj (homogeneousSubmodule (Fin n) k)).presheaf.germ _ _ hb := by
  let A := homogeneousSubmodule (Fin n) k
  let P := Proj A
  let U := Proj.basicOpen A (X b)
  let l := chartι k b
  let x := l u
  let R := CommRingCat.of (Away A (X b))
  let bIso := Proj.basicOpenIsoSpec A (X b)
    ((mem_homogeneousSubmodule 1 (X b)).mpr (isHomogeneous_X k b)) Nat.one_pos
  have hx : x ∈ U := hb
  let toSpec := U.fromSpecStalkOfMem x hx
  have : IsOpenImmersion l := chartι_isOpenImmersion k b
  have hto : Spec.map (l.stalkMap u) ≫ toSpec = (Spec R).fromSpecStalk u ≫ bIso.inv := by
    apply (cancel_mono U.ι).mp
    calc
      (Spec.map (l.stalkMap u) ≫ toSpec) ≫ U.ι =
          Spec.map (l.stalkMap u) ≫ P.fromSpecStalk x :=
        (Category.assoc ..).trans (congrArg (Spec.map (l.stalkMap u) ≫ ·)
          (U.fromSpecStalkOfMem_ι x hx))
      _ = (Spec R).fromSpecStalk u ≫ l := Scheme.SpecMap_stalkMap_fromSpecStalk l
      _ = ((Spec R).fromSpecStalk u ≫ bIso.inv) ≫ U.ι := (Category.assoc ..).symm
  let a : R ⟶ (Spec R).presheaf.stalk u := StructureSheaf.toStalk R u
  change a ≫ chartStalkInv b u = Proj.awayToSection A (X b) ≫ P.presheaf.germ U x hx
  have hι : chartStalkInv b u ≫ l.stalkMap u = 𝟙 _ := IsIso.inv_hom_id _
  rw [← cancel_mono (l.stalkMap u), Category.assoc a, hι, Category.comp_id]
  apply Spec.map_injective
  calc
    Spec.map a = (Spec R).fromSpecStalk u :=
      (Spec.fromSpecStalk_eq' (R := R) (x := u)).symm
    _ = (Spec R).fromSpecStalk u ≫ bIso.inv ≫ bIso.hom := by simp
    _ = (Spec.map (l.stalkMap u) ≫ toSpec) ≫ bIso.hom := by rw [hto, Category.assoc]
    _ = Spec.map ((Proj.awayToSection A (X b) ≫ P.presheaf.germ U x hx) ≫ l.stalkMap u) := by
      have hdescr : bIso.hom = U.toSpecΓ ≫ Spec.map (Proj.awayToSection A (X b)) := rfl
      rw [Spec.map_comp, Spec.map_comp, hdescr, Category.assoc]
      congr 1
      exact U.fromSpecStalkOfMem_toSpecΓ_assoc x hx _

open HomogeneousLocalization in
private noncomputable def chartToGeneric {k : Type} [Field k] {n : ℕ}
    {V : Scheme.{0}} [IsIntegral V]
    (g : V ⟶ Proj (homogeneousSubmodule (Fin n) k)) (b : Fin n)
    (u : Spec (.of (Away (homogeneousSubmodule (Fin n) k) (X b))))
    (hu : chartι k b u = g (genericPoint V)) :
    CommRingCat.of (Away (homogeneousSubmodule (Fin n) k) (X b)) ⟶ V.functionField :=
  StructureSheaf.toStalk _ u ≫ chartStalkInv b u ≫
    ((Proj (homogeneousSubmodule (Fin n) k)).presheaf.stalkCongr (.of_eq hu)).hom ≫
    g.stalkMap (genericPoint V)

open HomogeneousLocalization in
private theorem chart_stalk_ratios {k : Type} [Field k] {n : ℕ}
    {V Y : Scheme.{0}} [IsIntegral V] [IsIntegral Y]
    (i : Y ⟶ Proj (homogeneousSubmodule (Fin n) k)) [IsClosedImmersion i]
    (f : V ⟶ Y) (hf : Vojta.Birat f) (b : Fin n) (u : Spec (.of (Away
      (homogeneousSubmodule (Fin n) k) (X b))))
    (hu : chartι k b u = (f ≫ i) (genericPoint V)) :
    let π := f ≫ i ≫ projection k n
    letI := (baseAtGeneric π).hom.toAlgebra
    let m := chartToGeneric (f ≫ i) b u hu
    let r : {j : Fin n // j ≠ b} → V.functionField := fun j ↦ m
      (HomogeneousLocalization.mk ⟨1, ⟨X j.val, isHomogeneous_X k j.val⟩,
        ⟨X b, isHomogeneous_X k b⟩, Submonoid.mem_powers _⟩)
    IntermediateField.adjoin k (Set.range r) = ⊤ := by
  classical
  intro π m r
  let R := Away (homogeneousSubmodule (Fin n) k) (X b)
  let := (baseAtGeneric π).hom.toAlgebra
  let A := homogeneousSubmodule (Fin n) k
  let c : CommRingCat.of k ⟶ CommRingCat.of R :=
    CommRingCat.ofHom ((algebraMap (A 0) R).comp (algebraMap k (A 0)))
  let l := chartι k b
  let P := Proj A
  let η := genericPoint V
  let t : (Spec (.of R)).presheaf.stalk u ⟶ V.functionField :=
    chartStalkInv b u ≫ (P.presheaf.stalkCongr (.of_eq hu)).hom ≫ (f ≫ i).stalkMap η
  have hstalk : baseAtGeneric π = c ≫ m := by
    have hl : l ≫ projection k n = Spec.map c := by
      dsimp only [l, chartι, projection]
      rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
      rfl
    have ht (a z : P) (h : a = z) :
        Spec.map (P.presheaf.stalkCongr (.of_eq h)).hom ≫ P.fromSpecStalk a =
          P.fromSpecStalk z := by subst z; simp
    have hcomp : Spec.map t ≫ (Spec (.of R)).fromSpecStalk u ≫ l =
        V.fromSpecStalk η ≫ f ≫ i := by
      have : IsOpenImmersion l := chartι_isOpenImmersion k b
      dsimp only [t, chartStalkInv]
      simp only [Spec.map_comp, Category.assoc]
      rw [← Scheme.SpecMap_stalkMap_fromSpecStalk (f := l), ← Category.assoc
        (Spec.map (inv (l.stalkMap u))), ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id,
        Category.id_comp, ht _ _ hu,
        Scheme.SpecMap_stalkMap_fromSpecStalk]
    change baseAtGeneric π = c ≫ StructureSheaf.toStalk R u ≫ t
    apply Spec.map_injective
    calc
      Spec.map (baseAtGeneric π) = ((V.fromSpecStalk η ≫ f ≫ i) ≫ projection k n) := by
        rw [spec_baseAtGeneric]
        simp only [η, π, Category.assoc]
      _ = Spec.map t ≫ (Spec (.of R)).fromSpecStalk u ≫ Spec.map c := by
        rw [← hl, ← hcomp]
        simp only [Category.assoc]
      _ = Spec.map (c ≫ StructureSheaf.toStalk R u ≫ t) := by
        rw [Spec.map_comp c, spec_toStalk_comp (.of R) V.functionField u t, Category.assoc]
  obtain ⟨e, heC, heX⟩ := projective_chart k (Fin n) b
  have hpoly : (MvPolynomial.aeval r).toRingHom = m.hom.comp e.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change MvPolynomial.aeval r (C a) = m (e (C a))
      rw [MvPolynomial.aeval_C]
      change baseAtGeneric π a = m (e (C a))
      rw [hstalk, heC]
      rfl
    · intro j
      change MvPolynomial.aeval r (X j) = m (e (X j))
      rw [MvPolynomial.aeval_X]
      rw [heX]
  have hsurj : Function.Surjective t := by
    have := (birat_generic hf).2
    have : IsOpenImmersion l := chartι_isOpenImmersion k b
    dsimp only [t, chartStalkInv]
    rw [Scheme.Hom.stalkMap_comp]
    exact (ConcreteCategory.bijective_of_isIso (f.stalkMap η)).surjective.comp
      ((SurjectiveOnStalks.stalkMap_surjective i (f η)).comp
        ((ConcreteCategory.bijective_of_isIso
          (P.presheaf.stalkCongr (.of_eq hu)).hom).surjective.comp
            (ConcreteCategory.bijective_of_isIso (inv (l.stalkMap u))).surjective))
  apply top_unique
  intro z _
  obtain ⟨v, rfl⟩ := hsurj z
  let u' : PrimeSpectrum R := u
  have : u'.asIdeal.IsPrime := u'.isPrime
  let S := u'.asIdeal.primeCompl
  let : Algebra R ((Spec (.of R)).presheaf.stalk u) := (StructureSheaf.toStalk R u).hom.toAlgebra
  have : IsLocalization S ((Spec (.of R)).presheaf.stalk u) :=
    StructureSheaf.IsLocalization.to_stalk R u'
  obtain ⟨⟨a, s⟩, hv⟩ := IsLocalization.surj S v
  rw [IntermediateField.mem_adjoin_range_iff]
  refine ⟨e.symm a, e.symm s, ?_⟩
  have hm (a : R) : t (algebraMap R ((Spec (.of R)).presheaf.stalk u) a) = m a := rfl
  have hns : m s ≠ 0 := by
    rw [← hm]
    exact ((IsLocalization.map_units _ s).map t.hom).ne_zero
  change t v = (MvPolynomial.aeval r).toRingHom (e.symm a) /
    (MvPolynomial.aeval r).toRingHom (e.symm s)
  rw [hpoly]
  change t v = m (e (e.symm a)) / m (e (e.symm s))
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  apply (eq_div_iff hns).mpr
  rw [← hm, ← hm, ← map_mul]
  exact congrArg t hv

private theorem germ_stalkCongr_eq {P : Scheme.{0}} {U : P.Opens} {x y : P} (h : x = y)
    (hx : x ∈ U) (hy : y ∈ U) :
    P.presheaf.germ U x hx ≫ (P.presheaf.stalkCongr (.of_eq h)).hom =
      P.presheaf.germ U y hy := by subst y; simp

private theorem chartToGeneric_linear {k : Type} [Field k] {n : ℕ}
    {V : Scheme.{0}} [IsIntegral V]
    (g : V ⟶ Proj (homogeneousSubmodule (Fin n) k)) (b : Fin n)
    (u : Spec (.of (HomogeneousLocalization.Away (homogeneousSubmodule (Fin n) k) (X b))))
    (hu : chartι k b u = g (genericPoint V))
    (hb : g (genericPoint V) ∈ (referenceChart k n b).val)
    (a : homogeneousSubmodule (Fin n) k 1) :
    chartToGeneric g b u hu (chartLinearFraction k n b a) =
      g.stalkMap (genericPoint V) ((Proj (homogeneousSubmodule (Fin n) k)).presheaf.germ
        _ _ hb (chartLinearSection k n b a)) := by
  let A := homogeneousSubmodule (Fin n) k
  let P := Proj A
  let U := Proj.basicOpen A (X b)
  let R := CommRingCat.of (HomogeneousLocalization.Away A (X b))
  let x : P := chartι k b u
  let y : P := g (genericPoint V)
  have hy : y ∈ U := hb
  have hxy : x = y := hu
  have hx : x ∈ U := hxy ▸ hy
  let t : R ⟶ (Spec R).presheaf.stalk u := StructureSheaf.toStalk R u
  let c : P.presheaf.stalk x ⟶ P.presheaf.stalk y :=
    (P.presheaf.stalkCongr (.of_eq hu)).hom
  let e : P.presheaf.stalk y ⟶ V.functionField := g.stalkMap (genericPoint V)
  let s : R ⟶ Γ(P, U) := Proj.awayToSection A (X b)
  have h₁ : t ≫ chartStalkInv b u = s ≫ P.presheaf.germ U x hx := chart_stalk_germ b u hx
  have h₂ : P.presheaf.germ U x hx ≫ c = P.presheaf.germ U y hy := germ_stalkCongr_eq hu hx hy
  have h : chartToGeneric g b u hu = (s ≫ P.presheaf.germ U y hy) ≫ e := calc
    _ = (t ≫ chartStalkInv b u) ≫ c ≫ e := (Category.assoc t _ _).symm
    _ = (s ≫ P.presheaf.germ U x hx) ≫ c ≫ e := congrArg (· ≫ c ≫ e) h₁
    _ = (s ≫ P.presheaf.germ U y hy) ≫ e := by
      rw [Category.assoc s, ← Category.assoc (P.presheaf.germ U x hx), h₂, Category.assoc]
  exact congrArg (fun m : R ⟶ V.functionField ↦ m (chartLinearFraction k n b a)) h

private def coordForm (k : Type) [Field k] (n : ℕ) :
    Fin (n + 1) → homogeneousSubmodule (Fin n) k 1 :=
  Fin.cases (referenceForm k n) (fun j ↦ ⟨X j, isHomogeneous_X k j⟩)

private theorem coordForm_val {k : Type} [Field k] {n : ℕ} (j : Fin (n + 1)) :
    (coordForm k n j).val = zeroSumCoord k n j := by cases j using Fin.cases <;> rfl

private theorem coordForm_sum (k : Type) [Field k] (n : ℕ) : ∑ j, coordForm k n j = 0 := by
  rw [Fin.sum_univ_succ]
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_zero, Submodule.coe_sum, coordForm_val]
  simp [zeroSumCoord]

local instance {V : Scheme.{0}} (L : V.Modules) (p : V) :
    Module (V.presheaf.stalk p) (L.presheaf.stalk p : Type) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := V.presheaf) (M := L.val) p

private theorem generates_iff_isUnit_of_equiv {V : Scheme.{0}} (L : V.Modules)
    (p : V) (s : Γ(L, ⊤))
    (e : (L.presheaf.stalk p : Type) ≃ₗ[V.presheaf.stalk p] V.presheaf.stalk p) :
    Vojta.Generates L s p trivial ↔ IsUnit (e (L.presheaf.germ ⊤ p trivial s)) := by
  change Submodule.span _ {L.presheaf.germ ⊤ p trivial s} = ⊤ ↔ _
  rw [← (Submodule.map_injective_of_injective e.injective).eq_iff,
    Submodule.map_span, Set.image_singleton, Submodule.map_top,
    LinearMap.range_eq_top.mpr e.surjective]
  exact Ideal.span_singleton_eq_top

private theorem determinant_bound {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {V : Scheme.{0}} [IsIntegral V] (π : V ⟶ Spec (.of k)) [Smooth π]
    (hp : Vojta.Projective π) (d : ℕ) (hd : 1 ≤ d) (hdim : topologicalKrullDim V = d)
    (Δ : V.IdealSheafData) (hΔ : Vojta.HasSimpleNormalCrossings Δ)
    (L : V.Modules) (hL : Vojta.IsLine L) (n : ℕ) (hn : 2 ≤ n)
    (s : Fin (n + 1) → Γ(L, ⊤)) (hne : ∀ i, s i ≠ 0) (hs : ∑ i, s i = 0)
    (hbase : ∀ p : V, ∃ i, Vojta.Generates L (s i) p trivial)
    (hboundary : ∀ (i : Fin (n + 1)) (p : V), p ∉ Δ.support → Vojta.Generates L (s i) p trivial)
    (hfield : letI := (baseAtGeneric π).hom.toAlgebra
      ∃ r : Fin (n + 1) → V.functionField,
        (∀ i, L.presheaf.germ ⊤ (genericPoint V) trivial (s i) =
          r i • L.presheaf.germ ⊤ (genericPoint V) trivial (s 0)) ∧
        Algebra.trdeg k (IntermediateField.adjoin k (Set.range r)) = d)
    (hsub : NoVanishingSubsum Finset.univ s) :
    ∃ T : ℕ, 1 ≤ T ∧ T ≤ n.choose 2 ∧
      ∃ Li : V.Modules, Vojta.IsLine Li ∧
        Nonempty (Vojta.tensor L Li ≅ SheafOfModules.unit V.ringCatSheaf) ∧
        ∃ t : Γ(Vojta.tensor (Vojta.tensorPow (Vojta.logCanonicalBundle π Δ) T) Li, ⊤),
          t ≠ 0 := by
  obtain ⟨_, hq, T, hT, hTq, hsec⟩ :=
    logarithmic_determinant π hp d hd hdim Δ hΔ L hL n hn s hne hs hbase hboundary hfield hsub
  exact ⟨T, hT, hTq.trans (Nat.choose_le_choose 2 hq), hsec⟩

private theorem independent_products {k K ι : Type} [Field k] [Field K] [Algebra k K]
    [Fintype ι] {r : ι → K} (hr : AlgebraicIndependent k r) (m : ℕ) {c : K}
    (hc : c ≠ 0) :
    LinearIndependent k (fun a : ι → Fin m ↦ c * ∏ j, r j ^ (a j).val) := by
  let f : (ι → Fin m) → (ι →₀ ℕ) := fun a ↦ Finsupp.equivFunOnFinite.symm (Fin.val ∘ a)
  have hf : Function.Injective f := by
    intro a b h
    funext j
    exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) j)
  have hm := ((basisMonomials ι k).linearIndependent.comp f hf).map'
    (aeval r).toLinearMap
    (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp hr))
  have hscale := hm.map' (LinearMap.mulLeft k c)
    (LinearMap.ker_eq_bot.mpr (fun _ _ h ↦ mul_left_cancel₀ hc h))
  simpa only [Function.comp_def, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    coe_basisMonomials, aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), f, Finsupp.coe_equivFunOnFinite_symm]
    using hscale

open Vojta.Comparison AbcDConjecture.Transcendence.LineBundle in
private theorem big_of_independent_ratios {k : Type} [Field k] {V : Scheme.{0}} [IsIntegral V]
    (π : V ⟶ Spec (.of k)) (L : V.Modules) (hL : Vojta.IsLine L) (d : ℕ)
    (hd : 0 < d) (hdim : topologicalKrullDim V = d)
    (hfin : ∀ n, letI := sectionsOver π (Vojta.tensorPow L n)
      Module.Finite k Γ(Vojta.tensorPow L n, ⊤))
    {ι : Type} [Fintype ι] (hc : Fintype.card ι = d) (s₀ : Γ(L, ⊤))
    (h₀ : Vojta.Generates L s₀ (genericPoint V) trivial) (s : ι → Γ(L, ⊤))
    (r : ι → V.functionField)
    (hr : ∀ j, L.presheaf.germ ⊤ (genericPoint V) trivial (s j) =
      r j • L.presheaf.germ ⊤ (genericPoint V) trivial s₀)
    (hind : letI := (baseAtGeneric π).hom.toAlgebra; AlgebraicIndependent k r) :
    Vojta.Big π L := by
  classical
  let η := genericPoint V
  let := (baseAtGeneric π).hom.toAlgebra
  obtain ⟨B, hB⟩ := isLine_iff_exists_representation.mp hL
  obtain ⟨e⟩ := hB
  let u₀ := raw e s₀
  let u := raw e ∘ s
  have hu₀ := raw_reg e s₀
  have hu (j : ι) : B.Reg (u j) := raw_reg e (s j)
  have hu₀ne : u₀ η ≠ 0 := ((raw_generates e s₀ η trivial).mp h₀).ne_zero
  have hur (j : ι) : u j η = r j * u₀ η := by
    change raw e (s j) η = r j * raw e s₀ η
    rw [← raw_coord e (s j) η trivial, ← raw_coord e s₀ η trivial, hr j]
    exact (coord e η).map_smul (r j : V.presheaf.stalk η) _
  have hgrowth (m : ℕ) : m ^ d ≤ Vojta.dimensionOfSections π (Vojta.tensorPow L (m * d)) := by
    let M := Vojta.tensorPow L (m * d)
    obtain ⟨em⟩ := (show Represents B L from ⟨e⟩).pow (m * d)
    let w (a : ι → Fin m) := ∏ j, (u j ^ (a j).val * u₀ ^ (m - (a j).val))
    have hw (a : ι → Fin m) : (B ^ (m * d)).Reg (w a) := by
      have hfac (j : ι) : (B ^ m).Reg (u j ^ (a j).val * u₀ ^ (m - (a j).val)) := by
        have hpow : B ^ (a j).val * B ^ (m - (a j).val) = B ^ m := by
          rw [← pow_add, Nat.add_sub_of_le (a j).isLt.le]
        exact hpow ▸ ((hu j).pow (a j).val).mul (hu₀.pow (m - (a j).val))
      rw [← hc]
      change (B ^ (m * Finset.univ.card)).Reg (w a)
      dsimp only [w]
      generalize (Finset.univ : Finset ι) = F
      induction F using Finset.induction_on with
      | empty => simpa using hu₀.pow 0
      | insert j F hj ih =>
        rw [Finset.card_insert_of_notMem hj, Nat.mul_succ, pow_add, Finset.prod_insert hj, mul_comm]
        exact (hfac j).mul ih
    choose v hv using fun a ↦ lift_global em (hw a)
    let := sectionsOver π M
    let := stalkOver π
    let : Module.Finite k Γ(M, ⊤) := hfin (m * d)
    let ev : Γ(M, ⊤) →ₗ[k] V.functionField :=
      (LinearMap.proj η).comp (sectionToRaw π (coord em))
    have hev (a : ι → Fin m) : ev (v a) = u₀ η ^ (m * d) * ∏ j, r j ^ (a j).val := by
      change sectionToRaw π (coord em) (v a) η = _
      rw [← raw_eq_sectionToRaw π, hv]
      simp only [w, Finset.prod_apply, Pi.mul_apply, Pi.pow_apply, hur, mul_pow, mul_assoc,
        ← pow_add, Nat.add_sub_of_le (Fin.isLt _).le]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hc, ← pow_mul, mul_comm]
    have hi : LinearIndependent k v := (show LinearIndependent k (ev ∘ v) from by
      simp only [Function.comp_def, hev]
      exact independent_products hind m (pow_ne_zero _ hu₀ne)).of_comp ev
    simpa [Vojta.dimensionOfSections, M, Fintype.card_fun, hc] using hi.fintype_card_le_finrank
  refine ⟨d, hdim, d ^ d, Filter.frequently_atTop.mpr fun b ↦ ?_⟩
  refine ⟨b * d, Nat.le_mul_of_pos_right b hd, ?_⟩
  rw [mul_pow, mul_comm (b ^ d)]
  exact Nat.mul_le_mul_left _ (hgrowth b)

/-- The pulled-back homogeneous coordinates on a nondegenerate resolution are base-point free,
generate its function field by ratios, and are sections of a big line bundle. This supplies
the geometric inputs of both the general determinant and the surface determinant of §7. -/
public theorem resolution_coord_sections (k : Type) [Field k]
    [IsAlgClosed k] [CharZero k] (n : ℕ) (hn : 2 ≤ n)
    (H : (Proj (homogeneousSubmodule (Fin n) k)).Modules)
    (hH : Vojta.LineOf (referenceDivisor k n) H)
    {Y V : Scheme.{0}} (i : Y ⟶ Proj (homogeneousSubmodule (Fin n) k))
    (hi : Vojta.IsPositiveDimensionalSubvariety i)
    (hopen : ¬ Set.range i ⊆ coordinateBoundary k n ∪ subsumLocus k n) (f : V ⟶ Y)
    (hf : Vojta.Resolution (i ≫ projection k n) (i ⁻¹' coordinateBoundary k n) f) :
    letI : IsIntegral V := hf.1
    let π := f ≫ i ≫ projection k n
    letI := LogDet.fieldScalars π
    let L := (Scheme.Modules.pullback (f ≫ i)).obj H
    let Δ := Scheme.IdealSheafData.vanishingIdeal (.closure (f ⁻¹' (i ⁻¹' coordinateBoundary k n)))
    Vojta.Big π L ∧ ∃ d : ℕ, 1 ≤ d ∧ topologicalKrullDim Y = d ∧ topologicalKrullDim V = d ∧
      Algebra.trdeg k V.functionField = d ∧ ∃ s : Fin (n + 1) → Γ(L, ⊤),
      (∀ j, s j ≠ 0) ∧ ∑ j, s j = 0 ∧ NoVanishingSubsum Finset.univ s ∧
      (∀ p : V, ∃ j, Vojta.Generates L (s j) p trivial) ∧
      (∀ j (p : V), p ∉ Δ.support → Vojta.Generates L (s j) p trivial) ∧
      ∃ r : Fin (n + 1) → V.functionField, IntermediateField.adjoin k (Set.range r) = ⊤ ∧
        ∀ j, LogDet.genericValue L (s j) = r j • LogDet.genericValue L (s 0) := by
  classical
  dsimp only
  let πY := i ≫ projection k n
  let π := f ≫ πY
  let : IsIntegral Y := hi.1
  let : IsClosedImmersion i := hi.2.1
  let : IsIntegral V := hf.1
  let : Smooth π := hf.2.1
  let := projection_isProper k n
  have : LocallyOfFiniteType πY := by dsimp [πY]; infer_instance
  have hpoint := birat_generic hf.2.2.2.1
  have hg : (f ≫ i) (genericPoint V) ∉ coordinateBoundary k n ∪ subsumLocus k n := by
    rw [Scheme.Hom.comp_apply, hpoint.1]
    exact outside_locus_generic i (proper_boundary_union k n hn).1 hopen
  obtain ⟨d, hdim, hdtr⟩ := scheme_dim_trdeg π
  obtain ⟨dY, hdimY, hdtrY⟩ := scheme_dim_trdeg πY
  have hd_eq : dY = d := by
    exact_mod_cast hdtrY.symm.trans ((birat_trdeg πY hf.2.2.2.1).trans hdtr)
  have hd : 1 ≤ d := by
    have hp := hi.2.2
    rw [hdimY, hd_eq] at hp
    exact_mod_cast hp
  let Δ := Scheme.IdealSheafData.vanishingIdeal (.closure (f ⁻¹' (i ⁻¹' coordinateBoundary k n)))
  have hΔ : Vojta.HasSimpleNormalCrossings Δ := hf.2.2.2.2
  have hsupp : (Δ.support : Set V) = (f ≫ i) ⁻¹' coordinateBoundary k n := by
    dsimp only [Δ]
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact ((ProjectiveSpectrum.isClosed_zeroLocus ..).preimage (f ≫ i).continuous).closure_eq
  let g := f ≫ i
  let L := (Scheme.Modules.pullback g).obj H
  have hL : Vojta.IsLine L := Vojta.Comparison.isLine_pull g H hH.1
  obtain ⟨ψ, hψ⟩ := charted_sections k n hn H hH g
  let s : Fin (n + 1) → Γ(L, ⊤) := fun j ↦ ψ (coordForm k n j)
  have hgen (a : homogeneousSubmodule (Fin n) k 1) (p : V) :
      Vojta.Generates L (ψ a) p trivial ↔ g p ∈ Proj.basicOpen _ a.val := by
    obtain ⟨b, hb⟩ := exists_mem_referenceChart k n (g p)
    obtain ⟨e, he⟩ := hψ p b hb
    rw [generates_iff_isUnit_of_equiv L p _ e, he, isUnit_map_iff (g.stalkMap p).hom]
    exact isUnit_germ_chartLinearSection k n b a _ hb
  have hs : ∑ j, s j = 0 := by
    change (∑ j, ψ (coordForm k n j)) = 0
    rw [← map_sum, coordForm_sum, map_zero]
  have hbase (p : V) : ∃ j, Vojta.Generates L (s j) p trivial := by
    obtain ⟨b, hb⟩ := exists_mem_referenceChart k n (g p)
    exact ⟨b.succ, (hgen _ p).mpr hb⟩
  have hboundary (j : Fin (n + 1)) (p : V) (hp : p ∉ Δ.support) :
      Vojta.Generates L (s j) p trivial := by
    change p ∉ (Δ.support : Set V) at hp
    rw [hsupp] at hp
    apply (hgen _ p).mpr
    let x : ProjectiveSpectrum (homogeneousSubmodule (Fin n) k) := g p
    change (coordForm k n j).val ∉ x.asHomogeneousIdeal
    rw [coordForm_val]
    exact fun h ↦ hp (component_subset_boundary j
      ((ProjectiveSpectrum.mem_zeroLocus ..).mpr (Set.singleton_subset_iff.mpr h)))
  have hsub : NoVanishingSubsum Finset.univ s := by
    intro I hne hproper he
    let a := ∑ j ∈ I, coordForm k n j
    have hψzero : ψ a = 0 := (map_sum ψ _ _).trans he
    let p := genericPoint V
    have hl := (hgen a p).mpr (show g p ∈ Proj.basicOpen _ a.val from by
      let x : ProjectiveSpectrum (homogeneousSubmodule (Fin n) k) := g p
      change a.val ∉ x.asHomogeneousIdeal
      intro h
      have hz := (ProjectiveSpectrum.mem_zeroLocus (homogeneousSubmodule (Fin n) k)
        (x := x) (s := {a.val})).mpr (Set.singleton_subset_iff.mpr h)
      have ha : a.val = ∑ j ∈ I, zeroSumCoord k n j := by
        change (homogeneousSubmodule (Fin n) k 1).subtype a = _
        simp only [a, map_sum, Submodule.subtype_apply, coordForm_val]
      rw [ha] at hz
      exact coordinate_subsum_avoids _ hg I hne hproper hz)
    obtain ⟨b, hb⟩ := exists_mem_referenceChart k n (g p)
    obtain ⟨e, _⟩ := hψ p b hb
    have hu := (generates_iff_isUnit_of_equiv L p _ e).mp hl
    simp [hψzero] at hu
  have hne (j : Fin (n + 1)) : s j ≠ 0 := by
    have hi' : ({j} : Finset (Fin (n + 1))) ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩
      have he := congrArg Finset.card h
      simp at he
      omega
    simpa using hsub {j} (Finset.singleton_nonempty j) hi'
  let := (baseAtGeneric π).hom.toAlgebra
  let η := genericPoint V
  obtain ⟨b, hb⟩ := exists_mem_referenceChart k n (g η)
  have hu' : g η ∈ Set.range (chartι k b) := by
    change g η ∈ (chartι k b).opensRange
    unfold chartι
    rw [Proj.opensRange_awayι]
    exact hb
  obtain ⟨u, hu⟩ := hu'
  obtain ⟨e, he⟩ := hψ η b hb
  let q (j : Fin (n + 1)) : V.functionField := e (L.presheaf.germ ⊤ η trivial (s j))
  have hq (j : Fin (n + 1)) : q j = chartToGeneric g b u hu
      (chartLinearFraction k n b (coordForm k n j)) :=
    (he (coordForm k n j)).trans (chartToGeneric_linear g b u hu hb _).symm
  have hq0 : q 0 ≠ 0 := by
    have ho : η ∉ Δ.support := by
      change η ∉ (Δ.support : Set V)
      rw [hsupp]
      exact fun h ↦ hg (Or.inl h)
    exact ((generates_iff_isUnit_of_equiv L η _ e).mp (hboundary 0 η ho)).ne_zero
  have hqb : q b.succ = 1 := by
    rw [hq, show chartLinearFraction k n b (coordForm k n b.succ) = 1 by
      apply HomogeneousLocalization.val_injective
      rw [chartLinearFraction, HomogeneousLocalization.val_mk,
        Localization.mk_eq_mk', HomogeneousLocalization.val_one]
      apply IsLocalization.mk'_self, map_one]
  let r : Fin (n + 1) → V.functionField := fun j ↦ q j / q 0
  have hr (j : Fin (n + 1)) : L.presheaf.germ ⊤ η trivial (s j) =
      r j • L.presheaf.germ ⊤ η trivial (s 0) := by
    apply e.injective
    rw [e.map_smul (r j : V.presheaf.stalk η)]
    change q j = (q j / q 0) * q 0
    exact (div_mul_cancel₀ _ hq0).symm
  have hadj : IntermediateField.adjoin k (Set.range r) = ⊤ := by
    let F := IntermediateField.adjoin k (Set.range r)
    have hm (j : Fin (n + 1)) : r j ∈ F :=
      IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)
    apply top_unique
    rw [← chart_stalk_ratios i f hf.2.2.2.1 b u hu]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j, rfl⟩
    have heq : r j.val.succ / r b.succ = q j.val.succ := by
      dsimp only [r]
      rw [hqb, div_div_div_cancel_right₀ hq0, div_one]
    change chartToGeneric g b u hu (chartLinearFraction k n b (coordForm k n j.val.succ)) ∈ F
    rw [← hq, ← heq]
    exact F.div_mem (hm _) (hm _)
  have h₀ : Vojta.Generates L (s 0) η trivial := by
    exact (generates_iff_isUnit_of_equiv L η _ e).mpr (isUnit_iff_ne_zero.mpr hq0)
  have hbig : Vojta.Big π L := by
    have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range r)) V.functionField := by
      apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
      rw [hadj]
      infer_instance
    obtain ⟨S, _, hS, hbasis⟩ :=
      exists_isTranscendenceBasis_between (R := k) ∅ (Set.range r) (Set.empty_subset _)
        (by exact algebraicIndependent_empty)
    let F : Fintype S := (Set.finite_range r |>.subset hS).fintype
    let j : S → Fin (n + 1) := fun a ↦ Classical.choose (hS a.property)
    have hj (a : S) : r (j a) = a.val := Classical.choose_spec (hS a.property)
    have hc : Fintype.card S = d := by
      exact_mod_cast (Cardinal.mk_fintype S).symm.trans (hbasis.cardinalMk_eq_trdeg.trans hdtr)
    refine big_of_independent_ratios π L hL d hd hdim ?_ hc (s 0) h₀ (s ∘ j)
      (Subtype.val : S → V.functionField) (fun z ↦ ?_) hbasis.1
    · let := (Vojta.Comparison.projective_iff π).mp hf.2.2.1
      let := AbcDConjecture.AlgebraicGeometry.IsProjective.isProper (f := π)
      exact fun m ↦ (Vojta.Comparison.variety π).finite _ (Vojta.Comparison.isLine_powers L hL m)
    · exact hj z ▸ hr (j z)
  exact ⟨hbig, d, hd, hdimY.trans (congrArg (fun x : ℕ ↦ (x : WithBot ℕ∞)) hd_eq),
    hdim, hdtr, s, hne, hs, hsub, hbase, hboundary, r, hadj, hr⟩

/-- Every resolution of a subvariety off the explicit loci has big log canonical bundle
and contains the reciprocal of a bounded positive integer in its slope set. -/
public theorem test_sections (k : Type) [Field k]
    [IsAlgClosed k] [CharZero k] (n : ℕ) (hn : 2 ≤ n)
    (H : (Proj (homogeneousSubmodule (Fin n) k)).Modules)
    (hH : Vojta.LineOf (referenceDivisor k n) H)
    {Y V : Scheme.{0}} (i : Y ⟶ Proj (homogeneousSubmodule (Fin n) k))
    (hi : Vojta.IsPositiveDimensionalSubvariety i)
    (hopen : ¬ Set.range i ⊆ coordinateBoundary k n ∪ subsumLocus k n) (f : V ⟶ Y)
    (hf : Vojta.Resolution (i ≫ projection k n) (i ⁻¹' coordinateBoundary k n) f) :
    let A := Vojta.logK (i ≫ projection k n) (i ⁻¹' coordinateBoundary k n) f
    Vojta.Big (f ≫ i ≫ projection k n) A ∧ ∃ T : ℕ, 1 ≤ T ∧ T ≤ n.choose 2 ∧
      1 / (T : ℝ) ∈ Vojta.slopes A ((Scheme.Modules.pullback (f ≫ i)).obj H) := by
  classical
  intro A
  let π := f ≫ i ≫ projection k n
  let : IsIntegral V := hf.1
  let : Smooth π := hf.2.1
  let := LogDet.fieldScalars π
  let L := (Scheme.Modules.pullback (f ≫ i)).obj H
  let Δ := Scheme.IdealSheafData.vanishingIdeal (.closure (f ⁻¹' (i ⁻¹' coordinateBoundary k n)))
  have hΔ : Vojta.HasSimpleNormalCrossings Δ := hf.2.2.2.2
  have hL : Vojta.IsLine L := Vojta.Comparison.isLine_pull _ _ hH.1
  obtain ⟨hbig, d, hd, -, hdim, hdtr, s, hne, hs, hsub, hbase, hboundary, r, hadj, hr⟩ :=
    resolution_coord_sections k n hn H hH i hi hopen f hf
  have hfield : Algebra.trdeg k (IntermediateField.adjoin k (Set.range r)) = d := by
    rw [hadj, IntermediateField.topEquiv.trdeg_eq, hdtr]
  obtain ⟨T, hT, hTn, Li, hLi, hinv, t, ht⟩ :=
    determinant_bound π hf.2.2.1 d hd hdim Δ hΔ L hL n hn s hne hs hbase hboundary
      ⟨r, hr, hfield⟩ hsub
  have hA : Vojta.IsLine A := by
    have hlog : ∃ M, Vojta.IsLogCanonicalBundle π Δ M :=
      ⟨_, Vojta.Geometry.logCanonical_realization_of_crossing π hΔ⟩
    have hchoice : Vojta.IsLogCanonicalBundle π Δ A := Classical.epsilon_spec hlog
    obtain ⟨K, B, hK, hB, ⟨iso⟩⟩ := hchoice
    exact Vojta.Comparison.isLine_iso _ _ iso.symm (Vojta.Comparison.isLine_tensor K B hK.1 hB.1)
  obtain ⟨hbigA, hslope⟩ :=
    positive_twist π hf.2.2.1 A L Li hA hL hLi hbig hinv T hT t ht
  exact ⟨hbigA, T, hT, hTn, hslope⟩

end AbcDConjecture.Threshold
