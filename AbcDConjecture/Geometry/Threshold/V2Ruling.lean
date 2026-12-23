/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Hyperplane
public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import AbcDConjecture.Geometry.Coordinate
import all AbcDConjecture.Geometry.Threshold.SubsumRuling
import AbcDConjecture.Geometry.Threshold.MarkedLineResolution
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionComparison
import AbcDConjecture.Vojta.Geometry.Exceptional.Comparison
import AbcDConjecture.Vojta.Geometry.Exceptional.ResolutionIndependence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.Ideal.Operations

/-! # Linear witnesses on the subsum locus -/

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped BigOperators

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Two marks give a log canonical line of degree zero on the identity resolution.
Resolution independence is needed here: a negative bigness statement about only one
resolution does not follow by unpacking `GeneralType`. -/
private theorem endpoints_not_generalType (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    let B := homogeneousSubmodule (Fin 2) k
    ¬ Vojta.GeneralType (projection k 2)
      (ProjectiveSpectrum.zeroLocus B {X (0 : Fin 2)} ∪
        ProjectiveSpectrum.zeroLocus B {X (1 : Fin 2)}) := by
  intro B
  obtain ⟨D, hcard, hclosed, he⟩ := endpoint_marking k
  suffices h : ¬ Vojta.GeneralType (projection k 2) (D : Set (Proj B)) from
    (congrArg (fun T ↦ ¬ Vojta.GeneralType (projection k 2) T) he).mp h
  have hclosed' : IsClosed (D : Set (Proj (homogeneousSubmodule (Fin 2) k))) := by
    rw [show (D : Set _) = ⋃ x ∈ D, ({x} : Set _) by ext x; simp]
    exact D.finite_toSet.isClosed_biUnion hclosed
  have : IsProper (projection k 2) := projection_isProper k 2
  have hresolution := (Vojta.Comparison.resolution_iff hclosed').mp
    ((marked_line_resolution k).1 D hclosed)
  rw [Vojta.Comparison.generalType_iff _ hclosed',
    Vojta.Geometry.canonicalSpec.logGeneral_iff hresolution,
    ← Vojta.Comparison.res_big_iff hclosed' hresolution]
  exact marked_line_identity_not_big k D hclosed hcard

/-- A point of the open part of the subsum locus lies on a line with two boundary points,
not of log general type. The graded quotient certifies linearity of the embedding. -/
public theorem exists_subsum_linear_witness
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ) (hn : 2 ≤ n)
    (x : Proj (homogeneousSubmodule (Fin n) k)) (hx : IsClosed {x})
    (hB : x ∈ subsumLocus k n) (hD : x ∉ coordinateBoundary k n) :
    let A := homogeneousSubmodule (Fin n) k
    let B := homogeneousSubmodule (Fin 2) k
    ∃ (φ : A →+*ᵍ B) (hφ : HomogeneousIdeal.irrelevant B ≤ (HomogeneousIdeal.irrelevant A).map φ),
      let f := Proj.map φ hφ
      Function.Surjective φ ∧ (∀ a : k, φ (C a) = C a) ∧ IsClosedImmersion f ∧
        f ≫ projection k n = projection k 2 ∧ x ∈ Set.range f ∧
        f ⁻¹' coordinateBoundary k n =
          ProjectiveSpectrum.zeroLocus B {X (0 : Fin 2)} ∪
            ProjectiveSpectrum.zeroLocus B {X (1 : Fin 2)} ∧
        ¬ Vojta.GeneralType (f ≫ projection k n) (f ⁻¹' coordinateBoundary k n) := by
  intro A B
  let x₀ : ProjectiveSpectrum A := x
  have hprod : (∏ j, zeroSumCoord k n j) ∉ x₀.asHomogeneousIdeal := fun h ↦
    hD ((ProjectiveSpectrum.mem_zeroLocus A x₀ _).mpr (Set.singleton_subset_iff.mpr h))
  have hxcoord (j : Fin (n + 1)) : zeroSumCoord k n j ∉ x₀.asHomogeneousIdeal := by
    intro h
    let : x₀.asHomogeneousIdeal.toIdeal.IsPrime := x₀.isPrime
    exact hprod (Ideal.IsPrime.prod_mem_iff.mpr ⟨j, Finset.mem_univ _, h⟩)
  let a : Fin n := ⟨0, by omega⟩
  have ha : x ∈ Proj.basicOpen A (X a) := hxcoord a.succ
  obtain ⟨v, _, hv⟩ := normalized_coordinates a x hx ha
  let p : Fin (n + 1) → k := fun j ↦ eval v (zeroSumCoord k n j)
  have hp (j : Fin (n + 1)) : p j ≠ 0 := fun h ↦
    hxcoord j ((hv 1 _ (zeroSumCoord_homogeneous k n j)).mpr h)
  have hsuc (j : Fin n) : p j.succ = v j := by simp [p]
  have htot : ∑ j, p j = 0 := by
    change ∑ j, eval v (zeroSumCoord k n j) = 0
    rw [← map_sum, Fin.sum_univ_succ]
    simp only [zeroSumCoord_zero, zeroSumCoord_succ, neg_add_cancel, map_zero]
  obtain ⟨I, hI, hlt, hm⟩ := hB
  have hIc : 2 ≤ Iᶜ.card := by
    have hcard := Finset.card_add_card_compl I
    rw [Fintype.card_fin] at hcard
    omega
  have hs : ∑ j ∈ I, p j = 0 := by
    change ∑ j ∈ I, eval v (zeroSumCoord k n j) = 0
    rw [← map_sum]
    refine (hv 1 _ ?_).mp ((ProjectiveSpectrum.mem_zeroLocus A x₀ _).mp hm (Set.mem_singleton _))
    exact Submodule.sum_mem (A 1) (fun j _ ↦ zeroSumCoord_homogeneous k n j)
  have ht : ∑ j ∈ Iᶜ, p j = 0 := by
    simpa only [hs, zero_add, htot] using I.sum_add_sum_compl p
  have hsurj := blockMap_surjective I p hp hI hIc
  have hbase := blockLine_projection I p hp hI hIc
  have hboundary := blockLine_boundary I p hp hI hIc hs ht
  refine ⟨blockMap I p, irrelevant_le_map_of_surjective _ hsurj, hsurj, blockMap_C I p,
    blockLine_closedImmersion I p hp hI hIc, hbase, ?_, hboundary, ?_⟩
  · apply blockLine_contains I p hp hI hIc x
    intro d g hg
    simpa only [hsuc] using hv d g hg
  · change ¬ Vojta.GeneralType (blockLine I p hp hI hIc ≫ projection k n)
      (blockLine I p hp hI hIc ⁻¹' coordinateBoundary k n)
    rw [hbase, hboundary]
    exact endpoints_not_generalType k

end AbcDConjecture.Threshold
