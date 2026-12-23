/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Ideal.Defs
public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Smooth.Regular
public import AbcDConjecture.Transcendence.Geo.Smooth.SNCBasic
public import AbcDConjecture.Transcendence.Geo.Smooth.SNCDefs
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Ideal.Decompose
import AbcDConjecture.Transcendence.Geo.Ideal.FG
import AbcDConjecture.Transcendence.Geo.Ideal.Multiplicity
import AbcDConjecture.Transcendence.Geo.Smooth.DimensionSmooth
import AbcDConjecture.Transcendence.Geo.Smooth.Split

/-!
# Simple normal crossing boundaries

Split a boundary into irreducible labels to identify its product with the reduced union.
Restricting to an open away from one factor leaves the intersections of the other labels.
-/

public section

open CategoryTheory AbcDConjecture

namespace AbcDConjecture.Transcendence.MumfordTate.A.Boundary

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.IdealSheafData
open AbcDConjecture.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry.Scheme
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom

universe u

variable {X : Scheme.{u}}
    {k : Type u} [Field k]
    {f : X ⟶ Sp k}
    {ι : Type*} [Fintype ι] {D : ι → X.IdealSheafData}

variable [CompactSpace X]

open _root_.IsLocalRing AbcDConjecture.IsLocalRing

omit [CompactSpace X] [Fintype ι] in
lemma snc_iff_jets [Finite ι] [PerfectField k] [Smooth f] :
    f.SNC D ↔
    ∀ x : X, ∃ z : active x D → maximalIdeal (X.presheaf.stalk x),
      LinearIndependent (ResidueField (X.presheaf.stalk x)) (fun i => jet _ (z i)) ∧
      ∀ i : active x D, (D i).stalk x = Ideal.span {(z i).val} := by
  constructor
  · intro h x
    obtain ⟨z,hz,he⟩ := h.coord x
    have hx (i) := ((mem_support_iff_stalk_le _).mp i.property)
      ((he i).ge (Ideal.subset_span rfl))
    exact ⟨fun i => ⟨_,hx i⟩, ((f.smoothAt x).coord_iff_jet _).mp hz, he⟩
  · intro h
    have := LocallyOfFiniteType.isLocallyNoetherian f
    refine ⟨inferInstance, inferInstance, fun i => fg (D i), fun x => ?_⟩
    obtain ⟨z,hz,he⟩ := h x
    exact ⟨_, ((f.smoothAt x).coord_iff_jet z).mpr hz, he⟩

end AbcDConjecture.Transcendence.MumfordTate.A.Boundary
