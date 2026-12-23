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
import AbcDConjecture.Geometry.Threshold.ModelComparison
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Transcendence.Geo.Proj.Projective
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionComparison
import AbcDConjecture.Vojta.Geometry.Exceptional.GeometricFacts
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import AbcDConjecture.Geometry.Threshold.NondegenerateResolution
import AbcDConjecture.Geometry.Threshold.SubsumRuling
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.KrullDimension

/-! # The exceptional set on the zero-sum hyperplane -/

open AlgebraicGeometry CategoryTheory MvPolynomial Limits

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem generalType_of_open (k : Type) [Field k] [IsAlgClosed k]
    [CharZero k] (n : ℕ) (hn : 2 ≤ n) {Y : Scheme.{0}}
    (i : Y ⟶ Proj (homogeneousSubmodule (Fin n) k)) (hi : Vojta.IsPositiveDimensionalSubvariety i)
    (ho : ¬ Set.range i ⊆ coordinateBoundary k n ∪ subsumLocus k n) :
    Vojta.GeneralType (i ≫ projection k n) (i ⁻¹' coordinateBoundary k n) := by
  obtain ⟨hp, -, -, -, -, hD, ⟨H, hH⟩, -⟩ := model k n hn
  let : IsIntegral Y := hi.1
  let : IsClosedImmersion i := hi.2.1
  let : AbcDConjecture.AlgebraicGeometry.IsProjective (projection k n) :=
    (Vojta.Comparison.projective_iff _).mp hp
  let : AbcDConjecture.AlgebraicGeometry.IsProjective i :=
    AbcDConjecture.AlgebraicGeometry.IsProjective.of_isClosedImmersion i
  have hproper : i ⁻¹' coordinateBoundary k n ≠ Set.univ := by
    intro he
    apply ho
    rintro _ ⟨y, rfl⟩
    exact Or.inl (Set.eq_univ_iff_forall.mp he y)
  obtain ⟨V, f, hf, -⟩ := Vojta.Comparison.exists_resolution_projective (π := i ≫ projection k n)
    (hD.preimage i.continuous) hproper
  exact ⟨V, f, hf, (test_sections k n hn H hH i hi ho f hf).1⟩

private theorem model_pair (k : Type) [Field k] [CharZero k] (n : ℕ) (hn : 2 ≤ n) :
    Vojta.Pair (projection k n) (coordinateBoundary k n) := by
  let K := AlgebraicClosure k
  let π := projection k n
  let a := Spec.algebraMap k K
  let Z := pullback π a
  let p := pullback.fst π a
  let π' := pullback.snd π a
  obtain ⟨-, hg, -, -, -, -, -, -, hchange⟩ := model k n hn
  obtain ⟨-, -, hdim, -, hopen, -, -⟩ := model K n hn
  obtain ⟨q, sq, hqD, -, -⟩ := hchange K
  let e := sq.isoPullback
  let i := e.inv
  let : GeometricallyIntegral π := hg
  let : GeometricallyIntegral π' := inferInstanceAs (GeometricallyIntegral (pullback.snd π a))
  let : IsIntegral Z := GeometricallyIntegral.isIntegral_of_subsingleton π'
  have hπ : i ≫ projection K n = π' := sq.isoPullback_inv_snd
  have hD : i ⁻¹' coordinateBoundary K n = p ⁻¹' coordinateBoundary k n := by
    rw [← hqD, ← Set.preimage_comp]
    exact congrArg (fun f : Z ⟶ _ ↦ f ⁻¹' coordinateBoundary k n) sq.isoPullback_inv_fst
  have hsub : Vojta.IsPositiveDimensionalSubvariety i := by
    exact ⟨inferInstance, inferInstanceAs (IsClosedImmersion e.inv),
      (IsHomeomorph.topologicalKrullDim_eq _ i.homeomorph.isHomeomorph).symm ▸ hdim⟩
  have hopen' : ¬ Set.range i ⊆ coordinateBoundary K n ∪ subsumLocus K n := by
    have hr : Set.range i = Set.univ := i.homeomorph.surjective.range_eq
    rw [hr]
    exact fun h ↦ hopen (Set.univ_subset_iff.mp h)
  have h := generalType_of_open K n hn i hsub hopen'
  rwa [hπ, hD] at h

/-- The geometric pair is of log general type, with no exceptional component besides
coordinate and proper subsum hyperplanes. -/
public theorem exception (k : Type) [Field k] [CharZero k]
    (n : ℕ) (hn : 2 ≤ n) :
    Vojta.Pair (projection k n) (coordinateBoundary k n) ∧
      Vojta.exceptionalLocus (projection k n) (coordinateBoundary k n) =
        coordinateBoundary k n ∪ subsumLocus k n := by
  let K := AlgebraicClosure k
  let π := projection k n
  let πK := projection K n
  let X := Proj (homogeneousSubmodule (Fin n) K)
  let D := coordinateBoundary k n
  let DK := coordinateBoundary K n
  let BK := subsumLocus K n
  obtain ⟨hp, hg, -, -, ho, hD, -, -, hchg⟩ := model k n hn
  obtain ⟨-, hgK, -, hcl, -⟩ := model K n hn
  let : AbcDConjecture.AlgebraicGeometry.IsProjective π := (Vojta.Comparison.projective_iff _).mp hp
  have hproper : D ≠ Set.univ := fun h ↦ ho (by change D ∪ _ = _; rw [h, Set.univ_union])
  let : GeometricallyIntegral π := hg
  let : GeometricallyIntegral πK := hgK
  let : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton πK
  let : IsProper πK := projection_isProper K n
  obtain ⟨q, sq, hqD, hqB, -⟩ := hchg K
  have pair := model_pair k n hn
  have hclosed := (Vojta.Comparison.exceptionalLocus_closed_ne_univ hD hproper pair).1
  have heq := Vojta.Comparison.preimage_exceptionalLocus_eq_exceptionalUnion hD hproper pair sq
  change q ⁻¹' Vojta.exceptionalLocus π D = Vojta.exceptionalUnion πK (q ⁻¹' D) at heq
  rw [hqD] at heq
  have hUnion : Vojta.exceptionalUnion πK DK = DK ∪ BK := by
    apply Set.Subset.antisymm
    · rintro x (hx | ⟨Y, i, hi, -, hbad, hx⟩)
      · exact Or.inl hx
      by_contra h
      apply hbad
      exact generalType_of_open K n hn i hi fun hsub ↦ h (hsub hx)
    · let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace πK
      have hclosed : IsClosed (Vojta.exceptionalUnion πK DK) :=
        heq ▸ hclosed.preimage q.continuous
      have hden : closure ((DK ∪ BK) ∩ closedPoints X) = DK ∪ BK :=
        (jacobsonSpace_iff X).mp inferInstance hcl
      rw [← hden]
      apply closure_minimal _ hclosed
      rintro x ⟨hx, hcx⟩
      by_cases hxD : x ∈ DK
      · exact Or.inl hxD
      · exact subsum_ruling n hn x hcx (hx.resolve_left hxD) hxD
  have hqsur : Function.Surjective q := by
    intro x
    let : Surjective (Spec.algebraMap k K) := ⟨Function.surjective_to_subsingleton _⟩
    obtain ⟨z, hz⟩ := (inferInstance : Surjective (pullback.fst π (Spec.algebraMap k K))).1 x
    refine ⟨sq.isoPullback.inv z, ?_⟩
    change (sq.isoPullback.inv ≫ q) z = _
    rwa [sq.isoPullback_inv_fst]
  refine ⟨pair, Set.preimage_injective.mpr hqsur ?_⟩
  rw [Set.preimage_union, hqD, hqB]
  exact heq.trans hUnion

end AbcDConjecture.Threshold
