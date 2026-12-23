/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.OpenHeight.NoetherianDescent
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.Topology.KrullDimension
import AbcDConjecture.Transcendence.Geo.Point.Section
import AbcDConjecture.Vojta.Geometry.NoetherianInduction
import all AbcDConjecture.Vojta.Geometry.OpenHeight.NoetherianDescent
import AbcDConjecture.Vojta.Geometry.Scheme.GeometricIntegrality
import AbcDConjecture.Vojta.KrullDimension
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.Closure

/-! # Noetherian globalization over a fixed ground field -/

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AbcDConjecture.Vojta.Geometry.Descent

/-- It suffices to bound the rational points on birational patches of the positive-dimensional
geometrically integral closed ground-field subvarieties meeting the complement of `B`. -/
public theorem globalize_rational {k : Type} [Field k]
    [CharZero k] {X : Scheme.{0}} [NoetherianSpace X] (π : X ⟶ Spec (.of k)) (B : Set X)
    (h : X → ℝ) (cost : Pt π k → ℝ) (hn : ∀ x, 0 ≤ cost x)
    (patch : ∀ {Y : Scheme.{0}} [IsIntegral Y] (i : Y ⟶ X) [IsClosedImmersion i]
      [GeometricallyIntegral (i ≫ π)], 0 < topologicalKrullDim Y → i ⁻¹' B ≠ Set.univ →
        ∃ (V : Scheme.{0}) (f : V ⟶ Y), Birat f ∧ ∃ Z : Set V, IsClosed Z ∧ Z ≠ Set.univ ∧
          ∃ C : ℝ, ∀ v : Pt ((f ≫ i) ≫ π) k, v.val (IsLocalRing.closedPoint k) ∉ Z →
            h ((f ≫ i) (v.val (IsLocalRing.closedPoint k))) ≤
              cost (OpenHeight.pushforwardPt (f ≫ i) v) + C) :
    ∃ C : ℝ, ∀ x : Pt π k, x.val (IsLocalRing.closedPoint k) ∉ B →
      h (x.val (IsLocalRing.closedPoint k)) ≤ cost x + C := by
  classical
  let t := IsLocalRing.closedPoint k
  let P (s : X) (C : ℝ) : Prop :=
    ∀ x : Pt π k, x.val t = s → h s ≤ cost x + C
  have hmono (s : X) : Monotone (P s) := by
    intro a b hab ha x hx
    exact (ha x hx).trans (add_le_add_right hab _)
  have hstep {Y : Scheme.{0}} [IsIntegral Y] (i : Y ⟶ X) [IsClosedImmersion i]
      (hi : i ⁻¹' B ≠ Set.univ) :
      ∃ T : Set Y, IsClosed T ∧ T ≠ Set.univ ∧ ∃ C, ∀ y ∉ T, P (i y) C := by
    rcases subsingleton_or_nontrivial Y with hY | hY
    · let y : Y := Classical.arbitrary Y
      refine ⟨∅, isClosed_empty, Set.empty_ne_univ, h (i y), ?_⟩
      intro z _ x _
      rw [Subsingleton.elim z y]
      exact le_add_of_nonneg_left (hn x)
    let S : Set Y :=
      {y | ∃ p : Spec (.of k) ⟶ Y, p ≫ (i ≫ π) = 𝟙 _ ∧ y ∈ Set.range p}
    have hbase (x : Pt π k) : x.val ≫ π = 𝟙 _ := by
      simpa [Spec.algebraMap] using x.property
    by_cases hS : Dense S
    · have : GeometricallyIntegral (i ≫ π) := geom_integral_of_dense (i ≫ π) hS
      obtain ⟨V, f, hf, Z, hZ, hZne, C, hC⟩ :=
        patch i ((nontrivial_iff_topologicalKrullDim_pos Y).mp hY) hi
      obtain ⟨T, hT, hTne, lift⟩ := OpenHeight.lifts i hf hZ hZne
      refine ⟨T, hT, hTne, C, ?_⟩
      intro y hy x hx
      have : IsClosedImmersion x.val := isClosedImmersion_of_comp_eq_id π x.val (hbase x)
      obtain ⟨v, hvx, hvZ, _, _⟩ := lift y hy x.val hx
      let w : Pt ((f ≫ i) ≫ π) k := ⟨v, by rw [← Category.assoc, hvx, x.property]⟩
      have hw : OpenHeight.pushforwardPt (f ≫ i) w = x := Subtype.ext hvx
      have hs : (f ≫ i) (w.val (IsLocalRing.closedPoint k)) = i y :=
        (congrArg (fun p : Spec (.of k) ⟶ X ↦ p t) hvx).trans hx
      simpa only [hw, hs] using hC w hvZ
    · refine ⟨closure S, isClosed_closure, fun e ↦ hS (dense_iff_closure_eq.mpr e), 0, ?_⟩
      intro y hy x hx
      obtain ⟨p, hp⟩ := AbcDConjecture.AlgebraicGeometry.IsClosedImmersion.exists_lift_of_reduced
        x.val i (by
          rintro _ ⟨s, rfl⟩
          rw [Subsingleton.elim s t, hx]
          exact ⟨y, rfl⟩)
      have hpy : p t = y := i.isClosedEmbedding.injective
        ((congrArg (fun q : Spec (.of k) ⟶ X ↦ q t) hp).trans hx)
      exact (hy (subset_closure (show y ∈ S from
        ⟨p, by rw [← Category.assoc, hp, hbase x], t, hpy⟩))).elim
  obtain ⟨E, _, hE, C, hC⟩ := globalize B P hmono hstep
  exact ⟨C, fun x hx ↦ hC _ (fun he ↦ hx (hE he)) x rfl⟩

end AbcDConjecture.Vojta.Geometry.Descent
