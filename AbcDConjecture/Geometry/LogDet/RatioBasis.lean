/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.LogDet.Relation
public import AbcDConjecture.Geometry.LogDet.SchemeData
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.LinearAlgebra.Dimension.Finrank
import AbcDConjecture.Geometry.LogDet.GenericSection
import AbcDConjecture.Geometry.LogDet.RelationRank
import AbcDConjecture.Geometry.LogDet.SectionFrames
import AbcDConjecture.Transcendence.Shared.AffineDimension
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.WithBot
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Defs
import Mathlib.SetTheory.Cardinal.ENat
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Choose
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sober

/-! # Selecting independent ratios from sections of a line bundle -/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped BigOperators IntermediateField.algebraAdjoinAdjoin

namespace AbcDConjecture.LogDet

/-- The generic value determines a global section of a line bundle on an integral scheme. -/
theorem genericValue_injective {V : Scheme.{0}} [IsIntegral V]
    (L : V.Modules) (hL : Vojta.IsLine L) : Function.Injective (genericValue L) :=
  injective_genericGerm L (genericOfStalk_injective hL) (U := ⊤) trivial

/-- The degree bound only needs one nonempty affine chart: its dimension is the transcendence
degree of the common function field, and does not exceed the dimension of the scheme. -/
private theorem functionField_trdeg_le {k : Type} [Field k] {V : Scheme.{0}} [IsIntegral V]
    (π : V ⟶ Spec (.of k)) [LocallyOfFiniteType π] {d : ℕ} (hV : topologicalKrullDim V = d) :
    letI := fieldScalars π
    Algebra.trdeg k V.functionField ≤ d := by
  let := fieldScalars π
  obtain ⟨U, hU, hη, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : V.Opens)) (x := genericPoint V) trivial
  let : Nonempty U := ⟨⟨genericPoint V, hη⟩⟩
  let : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
  let A := Γ(V, U)
  let a : U ≤ π ⁻¹ᵁ ⊤ := by simp
  let ρ := (Scheme.ΓSpecIso (.of k)).inv ≫ π.appLE ⊤ U a
  let : Algebra k A := ρ.hom.toAlgebra
  have hft : Algebra.FiniteType k A := by
    apply RingHom.finiteType_algebraMap.mp
    exact (π.finiteType_appLE (isAffineOpen_top _) hU a).comp
      (RingHom.FiniteType.of_surjective _ <|
        ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv |>.2)
  have : IsScalarTower k A V.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    change V.germToFunctionField ⊤ (π.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) =
      V.germToFunctionField U (ρ c)
    simp only [ρ, Scheme.Hom.appLE, ConcreteCategory.comp_apply]
    exact (TopCat.Presheaf.germ_res_apply V.presheaf (homOfLE a) (genericPoint V) hη _).symm
  have : IsFractionRing A V.functionField := functionField_isFractionRing_of_isAffineOpen V U hU
  have : FaithfulSMul A V.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective A V.functionField)
  have : Algebra.IsAlgebraic A V.functionField :=
    (IsFractionRing.comap_isAlgebraic_iff (A := A) (K := V.functionField)).mpr inferInstance
  have htr : Algebra.trdeg k A = Algebra.trdeg k V.functionField := by
    simpa only [trdeg_eq_zero (R := A) (A := V.functionField), add_zero] using
      trdeg_add_eq k A (A := V.functionField)
  have hdim : ringKrullDim A ≤ d := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    change topologicalKrullDim (Spec A) ≤ d
    rw [← IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph, ← hV]
    exact topologicalKrullDim_subspace_le V (U : Set V)
  rw [Algebra.FiniteType.ringKrullDim_eq_trdeg k A, htr] at hdim
  exact Cardinal.toENat_le_natCast.mp (WithBot.coe_le_coe.mp hdim)

/-- A finite family whose generated subfield has full transcendence degree contains a basis. -/
private theorem select_ratio_basis {k K : Type} [Field k] [Field K] [Algebra k K]
    {n d : ℕ} (r : Fin (n + 1) → K)
    (hr : Algebra.trdeg k (IntermediateField.adjoin k (Set.range r)) = d)
    (hK : Algebra.trdeg k K ≤ d) :
    ∃ I : Fin d → Fin (n + 1), IsTranscendenceBasis k (r ∘ I) := by
  let F := IntermediateField.adjoin k (Set.range r)
  have hadd := trdeg_add_eq k F (A := K)
  change Algebra.trdeg k F + Algebra.trdeg F K = Algebra.trdeg k K at hadd
  change Algebra.trdeg k F = d at hr
  have heq : Algebra.trdeg k K = d := le_antisymm hK (by rw [← hadd, ← hr]; exact le_self_add)
  have hF : Algebra.IsAlgebraic F K := by
    apply trdeg_eq_zero_iff.mp
    rw [hr, heq] at hadd
    exact Cardinal.eq_of_add_eq_add_left (hadd.trans (add_zero (d : Cardinal)).symm)
      Cardinal.natCast_lt_aleph0
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range r)) K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := F)).mpr hF
  obtain ⟨S, hS, hB⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range r)
  have hcard : Cardinal.mk (Fin d) = Cardinal.mk S := by
    rw [Cardinal.mk_fin, hB.cardinalMk_eq_trdeg, heq]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  choose j hj using fun z : S ↦ hS z.property
  have hcomp : ((↑) : S → K) ∘ e = r ∘ (j ∘ e) := funext fun i ↦ (hj (e i)).symm
  exact ⟨j ∘ e, (isTranscendenceBasis_equiv' e hcomp).mpr hB⟩

/-- On an integral variety, coefficients in a rational frame detect all constant linear
relations. Full transcendence degree lets us select a basis from the coordinate ratios. -/
theorem ratio_basis {k : Type} [Field k] {V : Scheme.{0}}
    [IsIntegral V] (π : V ⟶ Spec (.of k)) [LocallyOfFiniteType π] {d : ℕ} (hd : 1 ≤ d)
    (hV : topologicalKrullDim V = d) (L : V.Modules) (hL : Vojta.IsLine L) {n : ℕ}
    (s : Fin (n + 1) → Γ(L, ⊤)) (hs : ∀ i, s i ≠ 0) (hsum : ∑ i, s i = 0) :
    letI := fieldScalars π
    letI := sectionScalars π L
    ∀ r : Fin (n + 1) → V.functionField,
      (∀ i, genericValue L (s i) = r i • genericValue L (s 0)) →
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range r)) = d →
      let q := Module.finrank k (Submodule.span k (Set.range s))
      2 ≤ q ∧ q ≤ n ∧
        (∀ (e : L.presheaf.stalk (genericPoint V)) (x : Fin (n + 1) → V.functionField),
          e ≠ 0 → (∀ i, genericValue L (s i) = x i • e) →
          relations k x = relations k s ∧ Module.finrank k (Submodule.span k (Set.range x)) = q) ∧
        (∀ i, genericValue L (s i) ≠ 0) ∧
        ∃ I : Fin d → Fin (n + 1), IsTranscendenceBasis k (r ∘ I) := by
  classical
  let := fieldScalars π
  let := sectionScalars π L
  change ∀ r, _
  intro r hr htr q
  let M := (L.presheaf.stalk (genericPoint V) : Type)
  let : Module k M := Module.compHom M (algebraMap k V.functionField)
  let g : Γ(L, ⊤) →ₗ[k] M :=
    { (L.presheaf.germ ⊤ (genericPoint V) trivial).hom with
      map_smul' := fun a v ↦ PresheafOfModules.germ_smul (R := V.presheaf) (M := L.val)
        (genericPoint V) ⊤ trivial (π.appTop ((Scheme.ΓSpecIso (.of k)).inv a)) v }
  have hg : Function.Injective g := genericValue_injective L hL
  have hne (i : Fin (n + 1)) : genericValue L (s i) ≠ 0 := by
    intro hi
    apply hs i
    exact hg (hi.trans g.map_zero.symm)
  have hrel (e : M) (x : Fin (n + 1) → V.functionField) (he : e ≠ 0)
      (hx : ∀ i, genericValue L (s i) = x i • e) : relations k x = relations k s := by
    let f : V.functionField →ₗ[k] M :=
      { toFun := fun z ↦ z • e
        map_add' := fun z w ↦ add_smul z w e
        map_smul' := fun a z ↦ mul_smul (algebraMap k V.functionField a) z e }
    have hf : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      exact (smul_eq_zero.mp hz).resolve_right he
    have hgf (i : Fin (n + 1)) : g (s i) = f (x i) := hx i
    ext c
    simp only [relations, LinearMap.mem_ker, Fintype.linearCombination_apply]
    calc
      _ ↔ f (∑ i, c i • x i) = f 0 := hf.eq_iff.symm
      _ ↔ g (∑ i, c i • s i) = g 0 := by simp only [map_sum, map_smul, map_zero, hgf]
      _ ↔ _ := hg.eq_iff
  have hrank := (relation_rank k s).1
  rw [Fintype.card_fin] at hrank
  change _ + q = n + 1 at hrank
  have hqle : q ≤ n := by
    have hone : (fun _ : Fin (n + 1) ↦ (1 : k)) ∈ relations k s := by
      simp only [relations, LinearMap.mem_ker, Fintype.linearCombination_apply, one_smul, hsum]
    have hpos : 1 ≤ Module.finrank k (relations k s) := by
      apply Submodule.one_le_finrank_iff.mpr
      intro hbot
      have hz : (fun _ : Fin (n + 1) ↦ (1 : k)) = 0 := by
        simpa only [hbot, Submodule.mem_bot] using hone
      exact one_ne_zero (congrFun hz 0)
    omega
  have hqge : 2 ≤ q := by
    let S := Submodule.span k (Set.range s)
    have : Module.Finite k S := Module.Finite.span_of_finite k (Set.finite_range s)
    have hmem (i : Fin (n + 1)) : s i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hpos : 1 ≤ q := by
      apply Submodule.one_le_finrank_iff.mpr
      intro hbot
      change S = ⊥ at hbot
      exact hs 0 (by simpa only [hbot, Submodule.mem_bot] using hmem 0)
    by_contra! hq
    have hq1 : q = 1 := by omega
    have hS : S = k ∙ s 0 := eq_span_singleton_of_mem_of_finrank_eq_one hq1 (hmem 0) (hs 0)
    have hbot : IntermediateField.adjoin k (Set.range r) = ⊥ := by
      apply IntermediateField.adjoin_eq_bot_iff.mpr
      rintro _ ⟨i, rfl⟩
      have hi := hmem i
      rw [hS] at hi
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hi
      have hge : genericValue L (s i) = algebraMap k V.functionField a • genericValue L (s 0) := by
        rw [← ha]
        exact g.map_smul a (s 0)
      have hre : r i = algebraMap k V.functionField a :=
        smul_left_injective V.functionField (hne 0) ((hr i).symm.trans hge)
      exact IntermediateField.mem_bot.mpr ⟨a, hre.symm⟩
    rw [hbot, trdeg_eq_zero] at htr
    exact (Nat.ne_of_gt hd) (by exact_mod_cast htr.symm)
  refine ⟨hqge, hqle, ?_, hne, select_ratio_basis r htr (functionField_trdeg_le π hV)⟩
  intro e x he hx
  have h := hrel e x he hx
  refine ⟨h, ?_⟩
  have hrankx := (relation_rank k x).1
  rw [h, Fintype.card_fin] at hrankx
  omega

end AbcDConjecture.LogDet
