/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Shared.AffineDimension
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.KrullDimension

/-!
# Dimension of a birational curve model

Compare dimension with the transcendence degree of the function field on affine charts.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

namespace AbcDConjecture.Plane

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]

private theorem affineOpen_dim (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
    topologicalKrullDim U = (Algebra.trdeg k (X.functionField : Type)).toENat := by
  let : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  let α := (Scheme.ΓSpecIso (.of k)).inv ≫ π.appLE ⊤ U (by exact le_top)
  let : Algebra k Γ(X, U) := α.hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := by
    apply RingHom.finiteType_algebraMap.mp
    exact (π.finiteType_appLE (isAffineOpen_top _) hU (e := le_top)).comp
      (RingHom.FiniteType.of_surjective ((Scheme.ΓSpecIso (.of k)).inv).hom
        (ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of k)).inv)).2)
  have hη : genericPoint X ∈ U := ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
    (by simpa using (show Nonempty U from inferInstance))
  have : IsScalarTower k Γ(X, U) (X.functionField : Type) := by
    apply IsScalarTower.of_algebraMap_eq'
    have h := X.presheaf.germ_res (homOfLE (le_top : U ≤ ⊤)) (genericPoint X) hη
    have e : α ≫ X.germToFunctionField U =
        (Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤ := by
      simp only [α, Scheme.Hom.appLE, Category.assoc]
      exact congrArg (fun h ↦ (Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ h) h
    exact (congrArg CommRingCat.Hom.hom e).symm
  have : IsFractionRing Γ(X, U) (X.functionField : Type) :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  have : Algebra.IsAlgebraic Γ(X, U) (X.functionField : Type) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors Γ(X, U))
  have : FaithfulSMul Γ(X, U) (X.functionField : Type) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (X.germToFunctionField_injective U)
  have ht := trdeg_add_eq k Γ(X, U) (A := (X.functionField : Type))
  rw [trdeg_eq_zero (R := Γ(X, U)), add_zero] at ht
  have he := hU.isoSpec.hom.homeomorph
  calc
    topologicalKrullDim U = topologicalKrullDim (PrimeSpectrum Γ(X, U)) :=
      he.isHomeomorph.topologicalKrullDim_eq _
    _ = ringKrullDim Γ(X, U) := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
    _ = (Algebra.trdeg k Γ(X, U)).toENat := Algebra.FiniteType.ringKrullDim_eq_trdeg _ _
    _ = _ := by rw [ht]

/-- The Krull dimension of an integral scheme locally of finite type over a field is the
transcendence degree of its function field. Any affine chart computes the dimension locally. -/
theorem curveModel_dim_eq_trdeg (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π] :
    letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
    topologicalKrullDim X = (Algebra.trdeg k (X.functionField : Type)).toENat := by
  let : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  have existsChart (x : X) : ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    exact ⟨U, hx, hU⟩
  apply le_antisymm
  · rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
    refine iSup_le fun Z ↦ ?_
    let x : X := Z.isIrreducible.genericPoint
    have hx : closure ({x} : Set X) = Z := Z.isIrreducible.closure_genericPoint Z.isClosed
    obtain ⟨U, hxU, hU⟩ := existsChart x
    let : Nonempty U := ⟨⟨x, hxU⟩⟩
    let W : IrreducibleCloseds U :=
      ⟨closure {⟨x, hxU⟩}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hmap : IrreducibleCloseds.map (fun y : U ↦ (y : X)) continuous_subtype_val W = Z := by
      apply SetLike.coe_injective
      change closure (Subtype.val '' closure ({⟨x, hxU⟩} : Set U)) = (Z : Set X)
      calc
        _ = closure (Subtype.val '' ({⟨x, hxU⟩} : Set U)) :=
          closure_image_closure continuous_subtype_val
        _ = _ := (congrArg closure Set.image_singleton).trans hx
    have hc : Order.coheight Z = Order.coheight W :=
      (congrArg Order.coheight hmap).symm.trans
        (IsOpenEmbedding.coheight_map U.isOpen.isOpenEmbedding_subtypeVal W)
    rw [hc]
    exact (Order.coheight_le_krullDim W).trans_eq (affineOpen_dim π hU)
  · obtain ⟨U, hxU, hU⟩ := existsChart (genericPoint X)
    let : Nonempty U := ⟨⟨genericPoint X, hxU⟩⟩
    rw [← affineOpen_dim π hU]
    exact topologicalKrullDim_subspace_le X U

end AbcDConjecture.Plane
