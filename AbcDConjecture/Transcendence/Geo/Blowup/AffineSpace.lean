/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Ideal.AffineSpace
public import AbcDConjecture.Transcendence.Geo.Blowup.Coordinates
public import AbcDConjecture.Transcendence.Geo.Blowup.Construction

/-! # Blowing up coordinate subspaces

We give explicit charts for blowing up a coordinate ideal in affine space.
The chart indexed by `i` in a set of coordinates `C` is again affine space,
mapping down by `AffineSpace.blow S C i`. The exceptional pulls back
to the `i`th coordinate ideal.

* `AffineSpace.blowCoords`: monomial substitution
* `IsBlowup.affineSpaceChart`: the open immersion
-/

@[expose] public section
noncomputable section

open AbcDConjecture _root_.AlgebraicGeometry
open CategoryTheory
open scoped nonZeroDivisors
open AbcDConjecture.Transcendence.TerminalAtlas

namespace AbcDConjecture.AlgebraicGeometry

open Scheme IdealSheafData

universe u
variable {S X : Scheme.{u}} {n : Type u}

namespace AffineSpace

open _root_.AlgebraicGeometry.AffineSpace

variable (S) (C : Set n) (i : n)

/-- Standard chart projection. -/
def blow : 𝔸(n; S) ⟶ 𝔸(n; S) :=
  homOfVector (𝔸(n; S) ↘ S) (blowCoords C i (coord S))

@[reassoc (attr := simp)]
lemma blow_over : blow S C i ≫ 𝔸(n; S) ↘ S = 𝔸(n; S) ↘ S :=
  homOfVector_over ..

@[simp]
lemma blow_appTop_coord (j : n) :
    (blow S C i).appTop (coord S j) = blowCoords C i (coord S) j :=
  homOfVector_appTop_coord ..

@[simp]
lemma blow_rawMap (j : n) :
    (blow S C i).rawMap (raw S j) = blowCoords C i (raw S) j := by
  funext x
  rw [rawMap_apply, blow_appTop_coord]
  unfold blowCoords
  split
  · rw [Pi.mul_apply, map_mul, raw_apply, raw_apply]
  · rw [raw_apply]

lemma blow_rawMap_apply (j : n) (x : 𝔸(n; S)) :
    (blow S C i).rawMap (raw S j) x = blowCoords C i (fun k ↦ raw S k x) j := by
  rw [blow_rawMap]
  unfold blowCoords
  split <;> rfl

lemma comp_blow_appTop_coord (g : X ⟶ 𝔸(n; S)) (j : n) :
    (g ≫ blow S C i).appTop (coord S j) =
      blowCoords C i (fun k ↦ g.appTop (coord S k)) j := by
  rw [Hom.comp_appTop, ConcreteCategory.comp_apply, blow_appTop_coord]
  exact map_blowCoords _ _ g.appTop.hom _ _

lemma comap_blow_coordIdeal : (coordIdeal S i).comap (blow S C i) = coordIdeal S i :=
  ext_stalk fun _ ↦ by
    rw [stalk_comap_coordIdeal, blow_rawMap, blowCoords_self, stalk_coordIdeal]

lemma comap_blow_coordSpan {i : n} (hi : i ∈ C) :
    (coordSpan S C).comap (blow S C i) = coordIdeal S i :=
  ext_stalk fun _ ↦ by
    simp only [stalk_comap_coordSpan, blow_rawMap_apply, stalk_coordIdeal]
    exact span_blowCoords C hi _

lemma blow_lift (f : X ⟶ 𝔸(n; S)) (w : n → Γ(X, ⊤))
    (e : ∀ i, f.appTop (coord S i) = w i)
    (hr : w i ∈ nonZeroDivisors _)
    (hd : ∀ j ∈ C, w i ∣ w j) : ∃! g, g ≫ blow S C i = f := by
  obtain ⟨z,hz⟩ := exists_blowCoords C i w hd
  let g := homOfVector (f ≫ 𝔸(n; S) ↘ S) z
  have og : g ≫ 𝔸(n; S) ↘ S = f ≫ 𝔸(n; S) ↘ S := homOfVector_over ..
  have cg : (fun j ↦ g.appTop (coord S j)) = z := funext (homOfVector_appTop_coord _ _)
  refine ⟨g, hom_ext (by rw [Category.assoc, blow_over, og]) (fun j ↦ by
    rw [comp_blow_appTop_coord, cg, hz, e]), ?_⟩
  intro g' he
  change g' ≫ blow S C i = f at he
  have cg' : (fun j ↦ g'.appTop (coord S j)) = z :=
    blowCoords_unique C i hr (funext fun j ↦ by rw [← comp_blow_appTop_coord, he, e]) hz
  exact hom_ext (by rw [og, ← he, Category.assoc, blow_over])
    (fun j ↦ congrFun (cg'.trans cg.symm) j)

lemma final_blow [Finite n] {i : n} (hi : i ∈ C) :
    Final (chartCondition (coordIdeal_le S C hi)) (blow S C i) where
  good := by
    change ((coordSpan S C).comap (blow S C i)).IsCartier
    rw [comap_blow_coordSpan S C hi]
    exact isCartier_coordIdeal ..
  holds x := by
    change ((coordSpan S C).comap (blow S C i)).stalk x ≤
      ((coordIdeal S i).comap (blow S C i)).stalk x
    rw [comap_blow_coordSpan S C hi, comap_blow_coordIdeal]
  lift {X} f hf hc := by
    have hle (x : X) : ((coordSpan S C).comap f).stalk x ≤
        Ideal.span {X.presheaf.germ ⊤ x trivial (f.appTop (coord S i))} := by
      rw [← rawMap_apply, ← stalk_comap_coordIdeal]
      exact hc x
    change ((coordSpan S C).comap f).IsCartier at hf
    have hr (x : X) (_ : x ∈ (⊤ : X.Opens)) :=
      (hf.principal x).of_le_span (hle x)
    refine blow_lift S C i f _ (fun _ ↦ rfl) (nonZeroDivisors_of_germOs _ hr) fun j hj ↦
      dvd_of_germ _ _ hr fun x _ ↦ Ideal.mem_span_singleton.mp (hle x ?_)
    rw [stalk_comap_coordSpan, ← rawMap_apply]
    exact Ideal.subset_span ⟨⟨j,hj⟩,rfl⟩

end AffineSpace

namespace Scheme.IdealSheafData.IsBlowup

open AffineSpace

variable [Finite n] {C : Set n} {p : X ⟶ 𝔸(n; S)}
  (h : (coordSpan S C).IsBlowup p) (i : n) (hi : i ∈ C)

/-- Explicit chart on the blowup of a coordinate subspace. -/
def affineSpaceChart (i : n) (hi : i ∈ C) : 𝔸(n; S) ⟶ X :=
  h.lift (blow S C i) (final_blow S C hi).good

@[reassoc (attr := simp)]
lemma affineSpaceChart_fac : h.affineSpaceChart i hi ≫ p = blow S C i :=
  h.lift_fac ..

instance : IsOpenImmersion (h.affineSpaceChart i hi) :=
  (h.final.inclusion (final_blow S C hi) le_top _ (h.affineSpaceChart_fac i hi)).1

lemma range_affineSpaceChart :
    Set.range (h.affineSpaceChart i hi) = h.chart (coordIdeal_le S C hi) :=
  Set.ext (h.final.inclusion (final_blow S C hi) le_top _ (h.affineSpaceChart_fac i hi)).2

lemma exists_affineSpaceChart (x : X) :
    ∃ (i : n) (hi : i ∈ C), x ∈ Set.range (h.affineSpaceChart i hi) := by
  obtain ⟨⟨j,hj⟩,hj'⟩ := exists_le_stalk_comap _ h.isCartier
    (fun j : C ↦ coordIdeal S j.val) rfl x
  exact ⟨j,hj,by rw [h.range_affineSpaceChart]; exact hj'⟩

end Scheme.IdealSheafData.IsBlowup

end AbcDConjecture.AlgebraicGeometry
