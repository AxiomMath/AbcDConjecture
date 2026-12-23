/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.NoetherianSpace
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.RelClasses
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.Push
import Mathlib.Topology.Basic
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Sets.Closeds

/-!
# Uniform bounds by Noetherian induction
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AbcDConjecture.Vojta.Geometry

/-- If a uniform bound holds generically on every irreducible closed set not contained in `B`,
then a single bound holds outside some closed subset of `B`. -/
lemma noetherian_bound {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    {B : Set X} {ι : Type*} [SemilatticeSup ι] [Nonempty ι]
    (P : X → ι → Prop) (mono : ∀ x, Monotone (P x))
    (step : ∀ Z, IsClosed Z → IsIrreducible Z → ¬ Z ⊆ B →
      ∃ T, IsClosed T ∧ ¬ Z ⊆ T ∧ ∃ i, ∀ x ∈ Z, x ∉ T → P x i) :
    ∃ E, IsClosed E ∧ E ⊆ B ∧ ∃ i, ∀ x, x ∉ E → P x i := by
  suffices ∀ Z : Closeds X,
      ∃ E, IsClosed E ∧ E ⊆ B ∧ ∃ i, ∀ x ∈ (Z : Set X), x ∉ E → P x i by
    simpa using this ⊤
  intro Z
  induction Z using WellFoundedLT.induction with
  | ind Z ih =>
    by_cases h : (Z : Set X) ⊆ B
    · exact ⟨Z, Z.isClosed, h, Classical.arbitrary _, fun _ hx hn ↦ (hn hx).elim⟩
    have descend (T : Set X) (ht : IsClosed T) (hn : ¬ (Z : Set X) ⊆ T) :=
      ih ⟨_, Z.isClosed.inter ht⟩ (lt_of_le_not_ge Set.inter_subset_left
        (fun e ↦ hn fun _ hx ↦ (e hx).2))
    by_cases hp : IsPreirreducible (Z : Set X)
    · have hz : (Z : Set X).Nonempty := (Set.sdiff_nonempty.mpr h).mono Set.sdiff_subset
      obtain ⟨T, ht, hn, i, hi⟩ := step Z Z.isClosed ⟨hz, hp⟩ h
      obtain ⟨E, he, heB, j, hj⟩ := descend T ht hn
      refine ⟨E, he, heB, i ⊔ j, fun x hx hxE ↦ ?_⟩
      by_cases hxT : x ∈ T
      · exact mono x le_sup_right (hj x ⟨hx, hxT⟩ hxE)
      · exact mono x le_sup_left (hi x hx hxT)
    rw [isPreirreducible_iff_isClosed_union_isClosed] at hp
    push Not at hp
    obtain ⟨T, T', ht, ht', hle, hn, hn'⟩ := hp
    obtain ⟨E, he, heB, i, hi⟩ := descend T ht hn
    obtain ⟨E', he', heB', j, hj⟩ := descend T' ht' hn'
    refine ⟨_, he.union he', Set.union_subset heB heB', i ⊔ j, fun x hx hxE ↦ ?_⟩
    rcases hle hx with hxT | hxT
    · exact mono x le_sup_left (hi x ⟨hx, hxT⟩ (fun h ↦ hxE (.inl h)))
    · exact mono x le_sup_right (hj x ⟨hx, hxT⟩ (fun h ↦ hxE (.inr h)))

open Scheme.IdealSheafData

/-- Every irreducible closed subset is the image of an integral closed subscheme. -/
lemma exists_closed_subvar {X : Scheme.{0}} {Z : Set X} (hz : IsClosed Z) (hi : IsIrreducible Z) :
    ∃ (Y : Scheme.{0}) (i : Y ⟶ X), IsIntegral Y ∧ IsClosedImmersion i ∧ Set.range i = Z := by
  let S : Closeds X := ⟨Z, hz⟩
  let I := vanishingIdeal S
  have hclosed : (I.support : Set X) = Z := coe_support_vanishingIdeal S
  have : IrreducibleSpace I.subscheme := by
    change IrreducibleSpace (I.support : Set X)
    rw [hclosed]
    exact isIrreducible_iff_irreducibleSpace.mp hi
  have : IsReduced I.subscheme := by
    rw [IsReduced.iff_of_openCover _ I.subschemeCover.openCover]
    intro U
    apply (affine_isReduced_iff _).mpr
    exact (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)
  exact ⟨I.subscheme, I.subschemeι, isIntegral_of_irreducibleSpace_of_isReduced _, inferInstance,
    (range_subschemeι I).trans hclosed⟩

/-- Scheme version of `noetherian_bound`: it suffices to establish the bound generically on
integral closed subschemes whose image is not contained in `B`. -/
lemma globalize {X : Scheme.{0}} [NoetherianSpace X] {ι : Type*} [SemilatticeSup ι] [Nonempty ι]
    (B : Set X) (P : X → ι → Prop) (mono : ∀ x, Monotone (P x))
    (step : ∀ {Y : Scheme.{0}} [IsIntegral Y] (f : Y ⟶ X) [IsClosedImmersion f],
      f ⁻¹' B ≠ Set.univ → ∃ T, IsClosed T ∧ T ≠ Set.univ ∧ ∃ i, ∀ y ∉ T, P (f y) i) :
    ∃ E, IsClosed E ∧ E ⊆ B ∧ ∃ i, ∀ x, x ∉ E → P x i := by
  refine noetherian_bound P mono ?_
  intro Z hc hi hn
  obtain ⟨Y, f, _, _, rfl⟩ := exists_closed_subvar hc hi
  obtain ⟨T, ht, ne, i, h⟩ := step f (mt Set.preimage_eq_univ_iff.mp hn)
  refine ⟨f '' T, f.isClosedEmbedding.isClosedMap T ht, ?_, i, ?_⟩
  · rwa [← Set.preimage_eq_univ_iff, Set.preimage_image_eq _ f.isClosedEmbedding.injective]
  · rintro _ ⟨y, rfl⟩ hy
    exact h y (fun hyT ↦ hy ⟨y, hyT, rfl⟩)

end AbcDConjecture.Vojta.Geometry
