/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Ideal.Basic
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Ideals of scheme-theoretic images

Stalks on the image, for quasi-compact maps inducing
the topology. Also restriction of kernel to an open.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Filter Topology

open _root_.AlgebraicGeometry

namespace AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData

open _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.IdealSheafData
  AbcDConjecture.AlgebraicGeometry.Scheme
open AbcDConjecture.AlgebraicGeometry.Scheme (Raw RegAt exists_regAt)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (rawMap comp_rawMap rawMap_apply)

universe u

variable {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ Y)

lemma stalk_map_le (x : X) :
    stalk (I.map f) (f x) ≤ (stalk I x).comap (f.stalkMap x).hom := by
  rw [← Ideal.map_le_iff_le_comap, ← stalk_comap]
  exact stalk_mono (I.comap_map_le f) x

variable [QuasiCompact f]

lemma mem_stalk_map_iff {y : Y} {s : Raw Y} (hs : RegAt Y y s) :
    s y ∈ stalk (I.map f) y ↔
      ∀ᶠ x in Filter.comap f (𝓝 y), rawMap f s x ∈ stalk I x := by
  constructor
  · intro h
    exact ⟨{z | s z ∈ stalk (I.map f) z}, eventually_mem_stalk (I.map f) hs h,
      fun x hx => stalk_map_le I f x hx⟩
  · rintro ⟨V, hV, h⟩
    apply (Hom.mem_stalk_ker_iff (I.subschemeι ≫ f) hs).mpr
    refine ⟨V, hV, fun x hx => ?_⟩
    change rawMap (I.subschemeι ≫ f) s x = 0
    rw [comp_rawMap, RingHom.comp_apply, rawMap_apply,
      ← RingHom.mem_ker, ker_mapOs_subschemeι]
    exact @h (I.subschemeι x) hx

lemma stalk_map_of_isInducing (hf : IsInducing f) (x : X) :
    stalk (I.map f) (f x) = (stalk I x).comap (f.stalkMap x).hom := by
  refine le_antisymm (stalk_map_le I f x) ?_
  intro a ha
  obtain ⟨s, hs, rfl⟩ := exists_regAt Y a
  rw [mem_stalk_map_iff _ _ hs, ← hf.nhds_eq_comap]
  exact eventually_mem_stalk I (hs.map f x) ha

lemma stalk_map [IsPreimmersion f] (x : X) :
    stalk (I.map f) (f x) = (stalk I x).comap (f.stalkMap x).hom :=
  stalk_map_of_isInducing I f f.isEmbedding.isInducing x

lemma comap_map [IsPreimmersion f] : (I.map f).comap f = I := by
  apply ext_stalk
  intro x
  rw [stalk_comap, stalk_map]
  exact Ideal.map_comap_of_surjective _ (f.stalkMap_surjective x) _

end AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData
