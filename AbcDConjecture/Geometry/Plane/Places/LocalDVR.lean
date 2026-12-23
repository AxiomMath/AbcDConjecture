/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Places.Center
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import AbcDConjecture.Transcendence.Geo.Smooth.RegularSmooth
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.Sober

/-! # Closed stalks of smooth integral curves -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology IsLocalRing

namespace AbcDConjecture.Plane

variable {K : Type} [Field K] {V : Scheme.{0}}

/-- A closed point of an integral one-dimensional scheme has a one-dimensional stalk. -/
lemma curve_closed_stalk_ringKrullDim [IsIntegral V] (hdim : topologicalKrullDim V = 1)
    (p : V) (hp : IsClosed ({p} : Set V)) : ringKrullDim (V.presheaf.stalk p) = 1 := by
  have hdim' : Order.krullDim V = 1 :=
    (Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints).symm.trans hdim
  have hne : p ≠ genericPoint V := by
    intro h
    have hu : ({p} : Set V) = Set.univ := by
      rw [← hp.closure_eq, h]
      exact (genericPoint_spec V).def
    have : Subsingleton V := ⟨fun x y => by
      have hxp : x ∈ ({p} : Set V) := hu.symm ▸ Set.mem_univ x
      have hyp : y ∈ ({p} : Set V) := hu.symm ▸ Set.mem_univ y
      exact (Set.mem_singleton_iff.mp hxp).trans (Set.mem_singleton_iff.mp hyp).symm⟩
    have h0 : Order.krullDim V ≤ 0 := Order.krullDim_nonpos_iff_forall_isMax.mpr
      (fun x y _ => (Subsingleton.elim x y).ge)
    rw [hdim'] at h0
    exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) h0
  have hlt : p < genericPoint V := by
    apply lt_iff_le_not_ge.mpr
    refine ⟨Scheme.le_iff_specializes.mpr ((genericPoint_spec V).specializes trivial), ?_⟩
    intro h
    apply hne
    exact ((Scheme.le_iff_specializes.mp h).antisymm
      ((genericPoint_spec V).specializes trivial)).eq
  rw [ringKrullDim_stalk_eq_coheight]
  apply le_antisymm ((Order.coheight_le_krullDim p).trans hdim'.le)
  rw [Order.coheight_eq_krullDim_Ici]
  let a : Set.Ici p := ⟨p, Set.mem_Ici.mpr le_rfl⟩
  let b : Set.Ici p := ⟨genericPoint V, hlt.le⟩
  exact Order.one_le_krullDim_iff.mpr ⟨a, b, hlt⟩

/-- A closed stalk of a smooth integral curve over a field is a discrete valuation ring.
Projectivity and algebraic closedness are not needed for this local statement. -/
lemma curve_closed_stalk_dvr [IsIntegral V] (π : V ⟶ Spec (.of K)) [Smooth π]
    (hdim : topologicalKrullDim V = 1) (p : V) (hp : IsClosed ({p} : Set V)) :
    IsDiscreteValuationRing (V.presheaf.stalk p) := by
  let e : K ≃+* (Spec (.of K)).presheaf.stalk (π p) := by
    rw [Subsingleton.elim (π p) (closedPoint K)]
    exact (stalkClosedPointIso (.of K)).symm.commRingCatIsoToRingEquiv
  have hsm : (π.stalkMap p).hom.FormallySmooth := by
    apply (Scheme.Hom.mem_smoothLocus).mp
    rw [π.smoothLocus_eq_top]
    trivial
  have hs : IsRegularLocalRing (V.presheaf.stalk p) :=
    AbcDConjecture.RingHom.FormallySmooth.isRegularLocalRing
      ((RingHom.FormallySmooth.of_bijective e.bijective).comp hsm)
      ((RingHom.FiniteType.of_surjective e.toRingHom e.surjective).essFiniteType.comp
        (LocallyOfFiniteType.stalkMap π p))
  have he := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := V.presheaf.stalk p)).trans
    (curve_closed_stalk_ringKrullDim hdim p hp)
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at he
  exact IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp (by exact_mod_cast he)

end AbcDConjecture.Plane
