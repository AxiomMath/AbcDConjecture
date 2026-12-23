/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Blowup.Projective
public import AbcDConjecture.Transcendence.Geo.Resolution.Coproduct
import AbcDConjecture.Transcendence.Geo.Proj.AmpleClopen
import AbcDConjecture.Transcendence.Geo.Ideal.Map

/-!
# Lines, sections, ample unit loci and ideal sheaves on disjoint unions
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Resolution

open AbcDConjecture AbcDConjecture.AlgebraicGeometry _root_.AlgebraicGeometry
open CategoryTheory Limits Scheme LineBundle
open IdealSheafData Filter Topology

variable {ι : Type} {X : ι → Scheme.{0}}

lemma sigma_ample [_root_.Finite ι] {V : Set (∐ X :)}
    (h : ∀ i, AmpleUnit ((Sigma.ι X i) ⁻¹' V)) :
    AmpleUnit V := by
  have cover (y : (∐ X :)) : ∃ i : ι, y ∈ Set.range (Sigma.ι X i) :=
    (sigmaOpenCover X).exists_eq y
  have (i : ι) : IsOpenImmersion (Sigma.ι X i) := (sigmaOpenCover X).map_prop i
  have (i : ι) : IsClosedImmersion (Sigma.ι X i) := sigma_closed i
  choose M s hM hs hV using h
  obtain ⟨L,hL⟩ := sigma_line M
  obtain ⟨t,ht⟩ := sigma_raw s
  refine ⟨L,t,?_,?_,?_⟩
  · exact (isAmple_iff_clopen_cover _ cover).mpr fun i => by rw [hL]; exact hM i
  · intro y
    obtain ⟨i,x,rfl⟩ := cover y
    apply (regAt_pull_iff (Sigma.ι X i) x).mp
    rw [hL, ht]
    exact hs i x
  · intro y
    obtain ⟨i,x,rfl⟩ := cover y
    rw [← isUnit_map_iff ((Sigma.ι X i).stalkMap x).hom]
    change IsUnit ((Sigma.ι X i).rawMap t x) ↔ _
    rw [ht]
    exact hV i x

end AbcDConjecture.Transcendence.Resolution
