/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Descent.BigDifference
public import AbcDConjecture.Transcendence.Geo.Proj.Ample
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Vojta.Geometry.Height.WeilHeight
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Descent.Globalize
import AbcDConjecture.Descent.Margin
import AbcDConjecture.Descent.Patch
import AbcDConjecture.Transcendence.Geo.Point.Basic
import AbcDConjecture.Transcendence.Geo.Point.Local
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Vojta.Geometry.Birational.BigPullback
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionTransport
import AbcDConjecture.Vojta.Geometry.Counting.ContactIndicator
import AbcDConjecture.Vojta.Geometry.Height.Center
import AbcDConjecture.Vojta.Geometry.Height.LinearSystems
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Data.Set.Finite.Basic

/-! # Proposition 2.1: the height bound outside a prescribed exceptional subset -/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry (IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line pt)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap)

namespace AbcDConjecture.Vojta.Geometry.Descent

/-- Proposition 2.1. Local bigness on one chosen resolution per tested ground-field
subvariety bounds all rational points off the prescribed exception. For empty boundary the
complement is finite. -/
public theorem rational_height_bound_of_big_resolutions
    {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} (π : X ⟶ Spec (.of k))
    [IsProjective π] {H : Line X} (ha : H.IsAmple) {h : X → ℝ} (hh : IsWeil H h)
    (M : CountingModel π) {D : Set X} (hD : IsClosed D) (W : Set X) {c : ℝ} (hc : 0 < c)
    (res : ∀ {Y : Scheme.{0}} [IsIntegral Y] (i : Y ⟶ X) [IsClosedImmersion i]
      [GeometricallyIntegral (i ≫ π)], 0 < topologicalKrullDim Y → i ⁻¹' (D ∪ W) ≠ Set.univ →
        ∃ (V : Scheme.{0}) (f : V ⟶ Y) (_ : IsProjective ((f ≫ i) ≫ π)),
          IsIntegral V ∧ Smooth ((f ≫ i) ≫ π) ∧ Birat f ∧ NC ((f ≫ i) ≫ π) ((f ≫ i) ⁻¹' D) ∧
          BigDifference ((f ≫ i) ≫ π) (logCanonical ((f ≫ i) ≫ π) ((f ≫ i) ⁻¹' D))
            (lineMap (f ≫ i) H) c) :
    (∃ C : ℝ, ∀ x : Pt π k, x.val (IsLocalRing.closedPoint k) ∉ D ∪ W →
      c * h (x.val (IsLocalRing.closedPoint k)) ≤ count M D x + C) ∧
    (D = ∅ → {x : Pt π k | x.val (IsLocalRing.closedPoint k) ∉ W}.Finite) := by
  have : IsProper π := IsProjective.isProper π
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : IsNoetherian X := ⟨⟩
  obtain ⟨C, hC⟩ := globalize_rational π (D ∪ W) (fun z ↦ c * h z) (count M D)
    (M.count_nonneg D) (by
      intro Y _ i _ _ hdim hi
      obtain ⟨V, f, hproj, hV, hsmooth, hbir, hnc, hbig⟩ := res i hdim hi
      have hproper := IsProjective.isProper ((f ≫ i) ≫ π)
      have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian ((f ≫ i) ≫ π)
      have : GeometricallyIntegral ((f ≫ i) ≫ π) := by
        rw [Category.assoc]
        exact hbir.geomIntegral (i ≫ π)
      have : IsProper (f ≫ i ≫ π) := by rwa [← Category.assoc]
      have : IsProper f := IsProper.of_comp f (i ≫ π)
      have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (i ≫ π)
      have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (i ≫ π)
      have hA : Big (lineMap (f ≫ i) H) := by
        rw [AbcDConjecture.AlgebraicGeometry.Scheme.Hom.comp_lineMap]
        exact (ha.pull_affine i).big.pull_birat hbir
      obtain ⟨a, b, hb, hca, he⟩ := exists_qEff_margin _ hA hc hbig
      exact ⟨V, f, hbir, exists_height_patch π (f ≫ i) hD hnc M hh hA hb hca he⟩)
  refine ⟨⟨C, hC⟩, ?_⟩
  rintro rfl
  refine ((hh.northcott (F := k) centerSpec π ha (C / c)).preimage
    (f := fun p : Pt π k ↦ (⟨p.val⟩ : pt X k)) ?_).subset ?_
  · intro p _ q _ hpq
    exact Subtype.ext (congrArg pt.hom hpq)
  · intro p hp
    change p.val (IsLocalRing.closedPoint k) ∉ W at hp
    apply (le_div_iff₀' hc).mpr
    simpa only [pt.support, M.count_empty, zero_add] using hC p (by rwa [Set.empty_union])

end AbcDConjecture.Vojta.Geometry.Descent
