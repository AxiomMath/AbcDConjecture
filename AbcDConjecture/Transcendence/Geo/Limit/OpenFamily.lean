/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Limit.Base
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Topology.Compactness.Compact
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Open subschemes of a tower

A compatible family of opens defines a tower whose inclusions into the original tower
form a cartesian transformation. Pulling back a finite affine cover of the bottom
stage of a good tower gives compatible affine covers at every stage.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Transcendence.Spread.Tower

universe u

variable {I : Type u} [Preorder I] {X S : Tower I}

/-- An open family consists of opens preserved by preimage along every transition map. -/
def OpenFamily (S : Tower I) (U : ∀ i, (S.obj i).Opens) : Prop :=
  ∀ ⦃i j⦄ (h : i ≤ j), S.map h ⁻¹ᵁ U i = U j

/-- Pulling back an open at the bottom stage gives a compatible family of opens. -/
lemma openFamily_bot [OrderBot I] (S : Tower I) (U : (S.obj ⊥).Opens) :
    S.OpenFamily (fun _ => S.map bot_le ⁻¹ᵁ U) :=
  fun _ _ _ => by rw [← Scheme.Hom.comp_preimage, map_comp]

variable {U : ∀ i, (S.obj i).Opens} {V : ∀ i, (X.obj i).Opens}
  {g : ∀ i, X.obj i ⟶ S.obj i}

namespace OpenFamily

variable (hU : S.OpenFamily U)

include hU in
/-- The stagewise preimages of a compatible open family are compatible. -/
lemma preimage (hg : X.Natural S g) : X.OpenFamily (fun i => g i ⁻¹ᵁ U i) :=
  fun _ _ e => by rw [← Scheme.Hom.comp_preimage, hg e, Scheme.Hom.comp_preimage, hU e]

/-- Restrict a tower to a compatible family of opens. -/
@[implicit_reducible] def tower : Tower I where
  obj i := U i
  map h := (S.map h).resLE _ _ (hU h).ge
  map_refl i := by
    rw [← cancel_mono (U i).ι, Scheme.Hom.resLE_comp_ι, map_refl]
    simp
  map_comp {i _ _} _ _ := by
    rw [← cancel_mono (U i).ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
      ← Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι,
      Category.assoc, map_comp]

/-- The inclusions of a compatible open family form a cartesian transformation. -/
lemma cartesian : hU.tower.Cartesian S (fun i => (U i).ι) :=
  fun _ _ h => IsOpenImmersion.isPullback _ _ _ _ (Scheme.Hom.resLE_comp_ι ..).symm
    (by rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, hU h])

end OpenFamily

/-- A cartesian transformation remains cartesian when restricted to compatible open families. -/
lemma Cartesian.of_openFamily (hg : X.Cartesian S g)
    (hU : S.OpenFamily U) (hV : X.OpenFamily V) {a : ∀ i, (V i : Scheme) ⟶ (U i : Scheme)}
    (ha : ∀ i, a i ≫ (U i).ι = (V i).ι ≫ g i) :
    hV.tower.Cartesian hU.tower a := by
  refine Natural.cartesian_of_comp_eq ?_ hU.cartesian (hV.cartesian.comp hg) ha
  intro i j h
  rw [← cancel_mono (U i).ι, Category.assoc, ha, hV.cartesian.w_assoc, hg.w,
    Category.assoc, hU.cartesian.w, ← Category.assoc (a j), ha, Category.assoc]

/-- Restricting to a compatible open family and its preimage preserves cartesianness. -/
lemma Cartesian.restrict (hg : X.Cartesian S g) (hU : S.OpenFamily U) :
    (hU.preimage hg.natural).tower.Cartesian hU.tower (fun i => g i ∣_ U i) :=
  hg.of_openFamily _ _ fun i => morphismRestrict_ι (g i) (U i)

variable [OrderTop I] [S.Good]

/-- A good tower with a bottom stage has a finite compatible cover by affine opens. -/
lemma exists_affine_cover [OrderBot I] :
    ∃ (J : Type u) (_ : Finite J) (U : J → ∀ i, (S.obj i).Opens),
      (∀ j, S.OpenFamily (U j)) ∧ (∀ j i, IsAffineOpen (U j i)) ∧
      (∀ i, ⨆ j, U j i = (⊤ : (S.obj i).Opens)) := by
  let 𝒰 := (S.obj ⊥).affineCover.finiteSubcover
  exact ⟨𝒰.I₀, inferInstance, fun j _ => S.map bot_le ⁻¹ᵁ (𝒰.f j).opensRange,
    fun j => S.openFamily_bot (𝒰.f j).opensRange,
    fun j i => (isAffineOpen_opensRange (𝒰.f j)).preimage (S.map (bot_le (a := i))),
    fun i => (S.map (bot_le (a := i))).iSup_preimage_eq_top 𝒰.iSup_opensRange⟩

/-- Restricting a good tower to a compatible family of compact opens gives a good tower. -/
lemma OpenFamily.good [Stages I] (hU : S.OpenFamily U)
    (hc : ∀ i, IsCompact (U i : Set (S.obj i))) : hU.tower.Good := by
  refine hU.cartesian.good_of_qcqs (fun i => ?_) fun _ => inferInstance
  let : CompactSpace (U i).toScheme := isCompact_iff_compactSpace.mp (hc i)
  exact quasiCompact_of_compactSpace (U i).ι

end AbcDConjecture.Transcendence.Spread.Tower
