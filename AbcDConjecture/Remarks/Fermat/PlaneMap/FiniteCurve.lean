/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Basic.Nontrivial.Defs
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Order.KrullDimension
import Mathlib.Topology.Basic
import Mathlib.Topology.Closure
import Mathlib.Topology.Continuous
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Sober

/-! # Finiteness of proper dominant morphisms from curves

A proper dominant morphism from an irreducible Noetherian scheme of dimension at most one
to a scheme with at least two points is finite and surjective.
-/

open AlgebraicGeometry CategoryTheory Set TopologicalSpace

namespace AbcDConjecture.Remarks.Fermat

universe u

private theorem finite_closed_proper_subset {T : Type*} [TopologicalSpace T] [T0Space T]
    [IrreducibleSpace T] [NoetherianSpace T] (hT : topologicalKrullDim T ≤ 1) {D : Set T}
    (hD : IsClosed D) (hne : D ≠ univ) : D.Finite ∧ ∀ x ∈ D, IsClosed ({x} : Set T) := by
  obtain ⟨S, hS, hclosed, hirr, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hD
  have singleton (Z : Set T) (hZ : Z ∈ S) : ∃ p : T, Z = {p} ∧ IsClosed ({p} : Set T) := by
    obtain ⟨p, hp, hc⟩ := (hclosed Z hZ).exists_closed_singleton (hirr Z hZ).nonempty
    let A : IrreducibleCloseds T := ⟨Z, hirr Z hZ, hclosed Z hZ⟩
    let B : IrreducibleCloseds T := ⟨univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩
    have hproper : Z ≠ univ := fun h => hne (eq_univ_of_subset (subset_sUnion_of_mem hZ) h)
    have hmin : IsMin A := (Order.krullDim_le_one_iff.mp hT A).resolve_right fun hmax =>
      hproper (eq_univ_of_univ_subset (show B ≤ A from hmax (subset_univ _)))
    let P : IrreducibleCloseds T := ⟨{p}, isIrreducible_singleton, hc⟩
    have hPA : P ≤ A := singleton_subset_iff.mpr hp
    exact ⟨p, Subset.antisymm (show Z ⊆ {p} from hmin hPA) hPA, hc⟩
  refine ⟨hS.sUnion (fun Z hZ => ?_), ?_⟩
  · obtain ⟨p, rfl, -⟩ := singleton Z hZ
    exact finite_singleton p
  · intro x hx
    obtain ⟨Z, hZ, hxZ⟩ := mem_sUnion.mp hx
    obtain ⟨p, rfl, hp⟩ := singleton Z hZ
    rwa [mem_singleton_iff.mp hxZ]

/-- A proper dominant morphism from a Noetherian irreducible scheme of dimension at most one
onto a target with at least two points is finite and surjective. -/
public theorem finite_surjective_of_proper_dominant_curve {X Y : Scheme.{u}}
    [IrreducibleSpace X] [NoetherianSpace X] [Nontrivial Y] (f : X ⟶ Y)
    [IsProper f] [IsDominant f] (hX : topologicalKrullDim X ≤ 1) : IsFinite f ∧ Surjective f := by
  have hs : Surjective f := Surjective.of_universallyClosed_of_isDominant f
  refine ⟨?_, hs⟩
  suffices LocallyQuasiFinite f from IsFinite.of_isProper_of_locallyQuasiFinite f
  refine locallyQuasiFinite_iff_finite_preimage_singleton.mpr fun y => ?_
  by_cases hy : IsClosed ({y} : Set Y)
  · refine (finite_closed_proper_subset hX (hy.preimage f.continuous) ?_).1
    intro heq
    obtain ⟨z, hz⟩ := exists_ne y
    obtain ⟨x, hx⟩ := hs.surj z
    exact hz (hx.symm.trans (mem_singleton_iff.mp (heq.ge (mem_univ x))))
  · refine (finite_singleton (genericPoint X)).subset fun x hx => ?_
    change f x = y at hx
    have hgen : closure ({x} : Set X) = univ := by
      by_contra hne
      have hc := (finite_closed_proper_subset hX isClosed_closure hne).2 x (subset_closure rfl)
      exact hy (by simpa only [image_singleton, hx] using f.isClosedMap _ hc)
    exact mem_singleton_iff.mpr (IsGenericPoint.eq hgen (genericPoint_spec X))

end AbcDConjecture.Remarks.Fermat
