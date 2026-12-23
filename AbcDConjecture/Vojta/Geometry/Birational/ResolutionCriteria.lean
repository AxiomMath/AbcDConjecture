/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Birational.Morphism
public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Iso
import AbcDConjecture.Vojta.Geometry.Birational.IsomorphismLocus
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sober

/-!
# Birationality and presentations of reduced closed subschemes

For a separated dominant morphism locally of finite type between integral schemes,
birationality is equivalent to inducing an isomorphism on function fields. Reduced closed
subschemes of a fixed scheme with the same underlying image are isomorphic over that scheme.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.Vojta

open Geometry

variable {X Y : Scheme.{0}}

section

variable [IsIntegral X] [IsIntegral Y] {f : X ⟶ Y} [IsDominant f]

private lemma isIso_mapFn_of_isOpenImmersion (f : X ⟶ Y) [IsDominant f]
    [IsOpenImmersion f] : IsIso (mapFn f) := by
  change IsIso ((Y.presheaf.stalkCongr (Inseparable.of_eq (genericPoint_map f).symm)).hom ≫
    f.stalkMap (genericPoint X))
  infer_instance

/-- A birational morphism induces a bijection on function fields. -/
lemma Birat.bijective_mapFn (h : Birat f) : Function.Bijective (mapFn f) := by
  obtain ⟨U, i, _, _, _, _⟩ := h
  have : Nonempty U := i.denseRange.nonempty
  have : IsIntegral U := isIntegral_of_isOpenImmersion i
  have : IsIso (mapFn i) := isIso_mapFn_of_isOpenImmersion i
  have : IsIso (mapFn f) :=
    IsIso.of_isIso_fac_right (hh := isIso_mapFn_of_isOpenImmersion (i ≫ f))
      (mapFn_comp i f).symm
  exact ConcreteCategory.bijective_of_isIso (mapFn f)

end

namespace Geometry

/-- Two reduced closed immersions with the same image give isomorphic presentations. -/
lemma presentation_iso {Y' : Scheme.{0}} {i : Y ⟶ X} {j : Y' ⟶ X}
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    [IsClosedImmersion i] [IsClosedImmersion j] (h : Set.range i = Set.range j) :
    ∃ u : Y ⟶ Y', IsIso u ∧ u ≫ j = i := by
  have : Surjective (pullback.fst i j) := ⟨fun y ↦ by
    rw [← Set.mem_range, Scheme.Pullback.range_fst, ← h]
    exact Set.mem_range_self y⟩
  have : Surjective (pullback.snd i j) := ⟨fun y ↦ by
    rw [← Set.mem_range, Scheme.Pullback.range_snd, h]
    exact Set.mem_range_self y⟩
  have : IsIso (pullback.fst i j) := isIso_of_isClosedImmersion_of_surjective _
  have : IsIso (pullback.snd i j) := isIso_of_isClosedImmersion_of_surjective _
  refine ⟨inv (pullback.fst i j) ≫ pullback.snd i j, inferInstance, ?_⟩
  rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]

end Geometry

end AbcDConjecture.Vojta
