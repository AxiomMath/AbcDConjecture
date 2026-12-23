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
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Ideal.Defs
import AbcDConjecture.Transcendence.Geo.Smooth.Dimension
import AbcDConjecture.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib.Algebra.Module.SpanRank
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Sober

/-!
# Simple normal crossings on smooth curves

A proper reduced boundary has nonzero stalk ideals: on every nonempty affine open the
boundary misses the generic point, and germs of sections are injective. The regular local
rings of dimension one have a uniformizer, so every nonzero proper radical ideal is generated
by one parameter. The unit ideal is given by the empty product.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open Scheme.IdealSheafData

namespace AbcDConjecture.Vojta.Geometry

private lemma crossing_of_dim_le_one {R : Type} [CommRing R] [IsRegularLocalRing R]
    [IsDomain R] (hdim : ringKrullDim R ≤ 1) (I : Ideal R)
    (hne : I ≠ ⊥) (hrad : I.radical = I) : Crossing I := by
  have hdim' := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  have hrank : (maximalIdeal R).spanFinrank ≤ 1 := by
    have h := hdim'.trans_le hdim
    exact_mod_cast h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrank with hzero | hone
  · have hm : maximalIdeal R = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp hzero
    have hI : I = ⊤ := by
      by_contra ht
      exact hne (le_bot_iff.mp (hm ▸ le_maximalIdeal ht))
    refine ⟨Fin 0, inferInstance, Fin.elim0, Function.injective_of_subsingleton _, ?_, ?_,
      0, id, Function.injective_id, ?_⟩
    · simpa using hm
    · simpa [hzero] using hdim'.symm
    · simp [hI]
  · have hp : (maximalIdeal R).IsPrincipal :=
      ((Submodule.spanFinrank_eq_one_iff _).mp hone).1
    obtain ⟨t, ht⟩ := hp.principal
    have hparams : maximalIdeal R = Ideal.span (Set.range (fun _ : Fin 1 => t)) := by
      simpa using ht
    have hcard : ringKrullDim R = (Nat.card (Fin 1) : WithBot ℕ∞) := by
      simpa [hone] using hdim'.symm
    refine ⟨Fin 1, inferInstance, fun _ => t, Function.injective_of_subsingleton _, hparams,
      hcard, ?_⟩
    by_cases hI : I = ⊤
    · exact ⟨0, Fin.elim0, Function.injective_of_subsingleton _, by simp [hI]⟩
    · obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal R hp I hne
      have hn0 : n ≠ 0 := fun e => hI (by simp [hn, e])
      have hm : I = maximalIdeal R := by
        rw [← hrad, hn, Ideal.radical_pow _ hn0, (maximalIdeal.isMaximal R).isPrime.radical]
      exact ⟨1, id, Function.injective_id, by simpa [hm] using ht⟩

open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData
  (exists_mem_affine map_germOs_ideal mem_support_iff_stalk_ne_top stalk stalk_radical)

private lemma boundary_stalk_ne_bot {C : Scheme.{0}} [IsIntegral C]
    {D : Set C} (hD : IsClosed D) (hne : D ≠ Set.univ) (x : C) :
    stalk (vanishingIdeal (Closeds.closure D)) x ≠ ⊥ := by
  let I := vanishingIdeal (Closeds.closure D)
  have hη : genericPoint C ∉ I.support := by
    change genericPoint C ∉ (I.support : Set C)
    rw [coe_support_vanishingIdeal]
    change genericPoint C ∉ closure D
    rw [hD.closure_eq, (genericPoint_spec C).mem_closed_set_iff hD]
    exact fun h => hne (Set.eq_univ_of_univ_subset h)
  obtain ⟨U, hx⟩ := exists_mem_affine x
  have hηU : genericPoint C ∈ U.1 :=
    ((genericPoint_spec C).mem_open_set_iff U.1.isOpen).mpr ⟨x, Set.mem_univ _, hx⟩
  intro hb
  have hbU : I.ideal U = ⊥ := by
    apply (Ideal.map_eq_bot_iff_of_injective (germ_injective_of_isIntegral C x hx)).mp
    rwa [map_germOs_ideal]
  apply hη ((mem_support_iff_stalk_ne_top I).mpr ?_)
  rw [← map_germOs_ideal I U _ hηU, hbU, Ideal.map_bot]
  exact bot_ne_top

variable {k : Type} [Field k] {C : Scheme.{0}} [IsIntegral C]

/-- A proper closed boundary on a smooth integral curve has simple normal crossings. -/
lemma curve_snc (c : C ⟶ Spec (.of k)) [Smooth c] (dim : topologicalKrullDim C = 1)
    {D : Set C} (hD : IsClosed D) (hne : D ≠ Set.univ) :
    HasSimpleNormalCrossings (vanishingIdeal (Closeds.closure D)) := by
  intro x
  have := AbcDConjecture.AlgebraicGeometry.Scheme.Hom.isRegularLocalRing c x
  let I := vanishingIdeal (Closeds.closure D)
  have hdim : ringKrullDim (C.presheaf.stalk x) ≤ 1 := by
    rw [ringKrullDim_stalk_eq_coheight, ← dim]
    exact AbcDConjecture.AlgebraicGeometry.Scheme.coheight_le_dim x
  change Crossing (stalk I x)
  refine crossing_of_dim_le_one hdim _ (boundary_stalk_ne_bot hD hne x) ?_
  rw [← stalk_radical, ← vanishingIdeal_support,
    Closeds.ext (coe_support_vanishingIdeal (Closeds.closure D))]

/-- The identity of a smooth projective integral curve resolves any proper closed boundary. -/
lemma curve_resolution_id (c : C ⟶ Spec (.of k)) [Smooth c] (hc : Projective c)
    (dim : topologicalKrullDim C = 1) {D : Set C} (hD : IsClosed D) (hne : D ≠ Set.univ) :
    Resolution c D (𝟙 C) := by
  have hb : Birat (𝟙 C) := ⟨C, 𝟙 C, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hs : Smooth (𝟙 C ≫ c) := by simpa only [Category.id_comp] using (inferInstance : Smooth c)
  have hp : Projective (𝟙 C ≫ c) := by simpa only [Category.id_comp] using hc
  exact ⟨inferInstance, hs, hp, hb, curve_snc c dim hD hne⟩

end AbcDConjecture.Vojta.Geometry
