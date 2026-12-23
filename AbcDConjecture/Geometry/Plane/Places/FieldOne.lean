/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.KrullDimension
import AbcDConjecture.Geometry.Plane.Places.Projective
import AbcDConjecture.Transcendence.Shared.AffineDimension
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.Order.SuccPred.WithBot
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.ENat
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sober

/-! # The function field of an integral one-dimensional scheme -/

public section

namespace AbcDConjecture.Plane

open AbcDConjecture.Vojta.Unbounded.Four
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped IntermediateField

private theorem isCurve_of_trdeg_one {K F : Type} [Field K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] (htr : Algebra.trdeg K F = 1) : IsCurve K F := by
  obtain ⟨t, ht⟩ := Algebra.transcendental_def.mp (trdeg_ne_zero_iff.mp (htr ▸ one_ne_zero))
  let E := K⟮t⟯
  have hE : Algebra.Transcendental K E := by
    apply Algebra.transcendental_def.mpr
    refine ⟨⟨t, IntermediateField.mem_adjoin_simple_self K t⟩, ?_⟩
    exact (transcendental_algebraMap_iff (algebraMap E F).injective).mp ht
  have hEpos : 1 ≤ Algebra.trdeg K E := Cardinal.one_le_iff_ne_zero.mpr (trdeg_ne_zero_iff.mpr hE)
  have hsum : Algebra.trdeg K E + Algebra.trdeg E F = 1 := (trdeg_add_eq K E).trans htr
  have halg : Algebra.IsAlgebraic E F := by
    apply trdeg_eq_zero_iff.mp
    by_contra hn
    have htwo := add_le_add hEpos (Cardinal.one_le_iff_ne_zero.mpr hn)
    rw [hsum] at htwo
    norm_num at htwo
  have : Algebra.EssFiniteType E F := (Algebra.EssFiniteType.comp_iff K E F).mp inferInstance
  refine ⟨⟨t, ?_, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩⟩
  rintro ⟨a, rfl⟩
  exact ht (isAlgebraic_algebraMap a)

/-- An integral one-dimensional scheme locally of finite type over a field has a curve
function field in its structural algebra. No smoothness or characteristic hypothesis is needed. -/
theorem isCurve_of_locallyOfFiniteType_dim_one {K : Type} [Field K] {V : Scheme.{0}}
    [IsIntegral V] (π : V ⟶ Spec (.of K)) [LocallyOfFiniteType π]
    (hdim : topologicalKrullDim V = 1) :
    letI : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
    letI := ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤).hom.toAlgebra
    IsCurve K (V.functionField : Type) := by
  let : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
  let : Algebra K V.functionField :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤).hom.toAlgebra
  -- An affine open containing a non-generic point still has dimension one.
  have hpoint : ∃ p : V, p ≠ genericPoint V := by
    by_contra! h
    have : Subsingleton V := ⟨fun p q ↦ (h p).trans (h q).symm⟩
    have h0 := topologicalKrullDim_zero_of_discreteTopology V
    rw [hdim] at h0
    norm_num at h0
  obtain ⟨p, hp⟩ := hpoint
  obtain ⟨U, hU, hpU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := p) (by trivial)
  let : Nonempty U := ⟨⟨p, hpU⟩⟩
  have hgU : genericPoint V ∈ U := (genericPoint_spec V).mem_open_set_iff U.isOpen |>.mpr
    ⟨p, Set.mem_univ p, hpU⟩
  let A := Γ(V, U)
  let F := V.functionField
  let e : U ≃ₜ PrimeSpectrum A := Scheme.homeoOfIso hU.isoSpec
  have hdimA : topologicalKrullDim U = ringKrullDim A :=
    (e.isHomeomorph.topologicalKrullDim_eq _).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A)
  have hA : IsDomain A := inferInstance
  have hpos : 0 < ringKrullDim A := by
    apply Order.krullDim_pos_iff_of_orderBot.mpr
    exact ⟨⟨e ⟨p, hpU⟩, e ⟨genericPoint V, hgU⟩,
      fun h ↦ hp (congrArg Subtype.val (e.injective h))⟩⟩
  have hle : ringKrullDim A ≤ 1 := by
    rw [← hdimA, ← hdim]
    exact topologicalKrullDim_subspace_le V U
  let res : Γ(V, ⊤) ⟶ A := V.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
  let a : CommRingCat.of K ⟶ A := (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ res
  let : Algebra K A := a.hom.toAlgebra
  have hfinite : Algebra.FiniteType K A := by
    apply RingHom.finiteType_algebraMap.mp
    change a.hom.FiniteType
    have ht : (⊤ : V.Opens) ≤ π ⁻¹ᵁ (⊤ : (Spec (.of K)).Opens) := by simp
    have ha : π.appTop ≫ res = π.appLE ⊤ U (le_top.trans ht) := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      exact π.appLE_map ht (homOfLE (show U ≤ ⊤ from le_top)).op
    have hft := π.finiteType_appLE (isAffineOpen_top (Spec (.of K))) hU (le_top.trans ht)
    change (((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ res)).hom.FiniteType
    rw [ha]
    exact hft.comp (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).surjective)
  have htower : IsScalarTower K A F := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    change ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤) c =
      (V.germToFunctionField U) (a c)
    have hres : res ≫ V.germToFunctionField U = V.germToFunctionField ⊤ := by
      change V.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫
        V.presheaf.germ U (genericPoint V) hgU = V.presheaf.germ ⊤ (genericPoint V) trivial
      exact V.presheaf.germ_res _ _ _
    have heq : a ≫ V.germToFunctionField U =
        (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤ := by
      simp only [a, Category.assoc, hres]
    exact (ConcreteCategory.congr_hom heq c).symm
  have hfrac : IsFractionRing A F := functionField_isFractionRing_of_isAffineOpen V U hU
  have htrA : Algebra.trdeg K A = 1 := by
    rw [Algebra.FiniteType.ringKrullDim_eq_trdeg K A] at hpos hle
    apply Cardinal.toENat_eq_one.mp
    exact le_antisymm (WithBot.coe_le_coe.mp hle)
      (WithBot.coe_le_coe.mp ((WithBot.one_le_iff_pos _).mpr hpos))
  have halg : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic F (nonZeroDivisors A)
  have htr := trdeg_add_eq (A := F) K A
  rw [htrA, trdeg_eq_zero (R := A), add_zero] at htr
  have : Algebra.EssFiniteType A F := Algebra.EssFiniteType.of_isLocalization F (nonZeroDivisors A)
  have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.comp K A F
  exact isCurve_of_trdeg_one htr.symm

/-- The function field of an integral projective curve is a curve field, including for
singular curves. -/
theorem isCurve_of_projective_dim_one {K : Type} [Field K] {V : Scheme.{0}} [IsIntegral V]
    (π : V ⟶ Spec (.of K)) (hproj : Vojta.Projective π) (hdim : topologicalKrullDim V = 1) :
    letI : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
    letI := ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤).hom.toAlgebra
    IsCurve K (V.functionField : Type) := by
  have : IsProper π := isProper_of_vojta_projective hproj
  exact isCurve_of_locallyOfFiniteType_dim_one π hdim

end AbcDConjecture.Plane
