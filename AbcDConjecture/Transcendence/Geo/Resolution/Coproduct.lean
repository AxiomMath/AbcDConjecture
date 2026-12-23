/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import AbcDConjecture.Transcendence.Geo.Ideal.Map
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk

/-!
# Lines, sections, ample unit loci and ideal sheaves on disjoint unions
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Resolution

open AbcDConjecture AbcDConjecture.AlgebraicGeometry _root_.AlgebraicGeometry
open CategoryTheory Limits Scheme LineBundle
open IdealSheafData Filter Topology
open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.IdealSheafData

variable {ι : Type} {X : ι → Scheme.{0}}

local instance (i : ι) : IsOpenImmersion (Sigma.ι X i) := (sigmaOpenCover X).map_prop i

lemma sigma_closed (i : ι) : IsClosedImmersion (Sigma.ι X i) := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨j,x,rfl⟩ :=
      (show ∃ i : ι, y ∈ Set.range (Sigma.ι X i) from (sigmaOpenCover X).exists_eq y)
  refine ⟨_, ?_, (Sigma.ι X j).isOpenEmbedding.isOpen_range, Set.mem_range_self x⟩
  rintro _ ⟨x',rfl⟩ ⟨z,e⟩
  cases (sigmaι_eq_iff ..).mp e
  exact hy (Set.mem_range_self _)

attribute [local instance] sigma_closed

lemma sigma_raw (s : ∀ i, (X i).Raw) :
    ∃ t : (∐ X).Raw, ∀ i, (Sigma.ι X i).rawMap t = s i := by
  have h (y : (∐ X :)) : ∃ a, ∀ i x e, (Sigma.ι X i).stalkMapAt x y e a = s i x := by
    obtain ⟨i,x,rfl⟩ :=
      (show ∃ i : ι, y ∈ Set.range (Sigma.ι X i) from (sigmaOpenCover X).exists_eq y)
    obtain ⟨a, ha⟩ :=
      (ConcreteCategory.bijective_of_isIso ((Sigma.ι X i).stalkMap x)).surjective (s i x)
    refine ⟨a,fun j z e => ?_⟩
    cases (sigmaι_eq_iff ..).mp e
    exact ha
  choose t ht using h
  exact ⟨t, fun i => funext fun x => ht _ _ _ rfl⟩

lemma sigma_raw_unit (s : ∀ i, (X i).Rawˣ) :
    ∃ t : (∐ X).Rawˣ, ∀ i, (Sigma.ι X i).rawMap t = (s i).val := by
  obtain ⟨t,ht⟩ := sigma_raw fun i => (s i).val
  have u : IsUnit t := by
    refine Pi.isUnit_iff.mpr fun y => ?_
    obtain ⟨i,x,rfl⟩ :=
      (show ∃ i : ι, y ∈ Set.range (Sigma.ι X i) from (sigmaOpenCover X).exists_eq y)
    apply (isUnit_map_iff (((Sigma.ι X i).stalkMap x).hom) _).mp
    change IsUnit ((Sigma.ι X i).rawMap t x)
    rw [ht]
    exact Pi.isUnit_iff.mp (s i).isUnit x
  exact ⟨u.unit,ht⟩

lemma sigma_line (M : ∀ i, (X i).Line) :
    ∃ L : (∐ X).Line, ∀ i, (Sigma.ι X i).lineMap L = M i := by
  classical
  let P (y : (∐ X :)) (u : (∐ X).Rawˣ) :=
    ∃ i x, Sigma.ι X i x = y ∧ (M i).RegAt x ((Sigma.ι X i).rawMap u)
  have pull {i} {x} {u} (h : P (Sigma.ι X i x) u) :
      (M i).RegAt x ((Sigma.ι X i).rawMap u) := by
    obtain ⟨j,z,e,hz⟩ := h
    cases (sigmaι_eq_iff ..).mp e
    exact hz
  let a : Atlas (∐ X).𝒪 := {
    Frame := P
    cover := by
      intro y
      obtain ⟨i,x,rfl⟩ :=
      (show ∃ i : ι, y ∈ Set.range (Sigma.ι X i) from (sigmaOpenCover X).exists_eq y)
      obtain ⟨v,hv⟩ := (M i).exists_frame' x
      obtain ⟨u,hu⟩ := sigma_raw_unit (X := X) (Function.update 1 i v)
      exact ⟨u,i,x,rfl, by rwa [hu, Function.update_self]⟩
    eventually := by
      rintro y u ⟨i,x,rfl,h⟩
      exact ((Sigma.ι X i).isOpenEmbedding.isOpenMap.nhds_le x)
        (eventually_map.mpr (h.eventually.mono fun z hz => ⟨i,z,rfl,hz⟩))
    compat := by
      rintro y u v ⟨i,x,rfl,h⟩ hv
      apply Scheme.RegAt.line
      apply ((Sigma.ι X i).regAt_rawMap_iff x _).mp
      let w := Units.map (Sigma.ι X i).rawMap.toMonoidHom u
      rw [map_mul]
      exact (RegAt.frame_iff' (u := w) h).mp (pull hv) }
  refine ⟨a.line,fun i => ext_frame fun x => ?_⟩
  obtain ⟨u,h⟩ := a.cover (Sigma.ι X i x)
  exact ⟨Units.map (Sigma.ι X i).rawMap.toMonoidHom u,
    (a.regAt_line h).pull (Sigma.ι X i) x, pull h⟩

lemma sigma_ideal [_root_.Finite ι] (I : ∀ i, (X i).IdealSheafData) :
    ∃ J : (∐ X).IdealSheafData, ∀ i, J.comap (Sigma.ι X i) = I i := by
  let := Fintype.ofFinite ι
  refine ⟨∏ j, (I j).map (Sigma.ι X j), fun i => ?_⟩
  rw [IdealSheafData.comap_prod, Finset.prod_eq_single_of_mem i (Finset.mem_univ i),
    IdealSheafData.comap_map]
  intro j _ ne
  rw [one_eq_top, ← support_eq_bot_iff, support_comap, support_map]
  apply bot_unique
  intro x hx
  obtain ⟨y,e⟩ := closure_minimal (Set.image_subset_range ..)
    (Sigma.ι X j).isClosedEmbedding.isClosed_range
    (show Sigma.ι X i x ∈ closure ((Sigma.ι X j) '' ((I j).support : Set (X j))) from hx)
  cases (sigmaι_eq_iff ..).mp e
  exact (ne rfl).elim

end AbcDConjecture.Transcendence.Resolution
