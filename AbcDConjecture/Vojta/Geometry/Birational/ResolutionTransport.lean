/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Vojta.Geometry.Birational.Morphism
public import AbcDConjecture.Vojta.Geometry.Birational.Resolution
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Vojta.Geometry.Birational.Existence
import AbcDConjecture.Vojta.Geometry.Birational.IsomorphismLocus
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import AbcDConjecture.Vojta.Geometry.Scheme.GeometricIntegrality
import AbcDConjecture.Vojta.Geometry.Scheme.Image
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Topology.Irreducible

/-!
# Transport of log resolutions

Resolutions preserve geometric integrality and transport along extensions of the
base field. Resolving the closure of a graph gives lifts through proper maps that
are isomorphisms on a nonempty part of the image, and yields common resolutions.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory Limits
open AbcDConjecture.AlgebraicGeometry (Sp IsProjective)

namespace AbcDConjecture.Vojta

variable {k K : Type} [Field k] [Field K] {X Y X' Y' : Scheme.{0}}

namespace Geometry

lemma geom_integral_of_open (π : X ⟶ Sp k) [GeometricallyIntegral π]
    (f : Y ⟶ X) [IsOpenImmersion f] [Nonempty Y] :
    GeometricallyIntegral (f ≫ π) := by
  constructor
  intro L _ s Z i p h
  have : IsIntegral (pullback π s) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  obtain ⟨g, h₁, h₂⟩ := (IsPullback.of_hasPullback π s).exists_lift (i ≫ f) p
    ((Category.assoc _ _ _).trans h.w)
  have : IsOpenImmersion g := MorphismProperty.of_isPullback
    (.of_bot (by rwa [h₂]) h₁.symm (.of_hasPullback _ _)) inferInstance
  have : Surjective i := MorphismProperty.of_isPullback h.flip inferInstance
  have : Nonempty Z := i.surjective.nonempty
  exact isIntegral_of_isOpenImmersion g

end Geometry

lemma Birat.geomIntegral (π : X ⟶ Sp k) [GeometricallyIntegral π]
    [IsReduced Y] [IsLocallyNoetherian Y] {f : Y ⟶ X}
    (h : Birat f) : GeometricallyIntegral (f ≫ π) := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  obtain ⟨U, i, _, _, _, _⟩ := h
  have : Nonempty U := (i ≫ f).denseRange.nonempty
  exact Geometry.geom_integral_of_dominant (f ≫ π) i
    (by simpa only [Category.assoc] using Geometry.geom_integral_of_open π (i ≫ f))

namespace Geometry

namespace Resolves

variable {π : X ⟶ Sp k} {D : Set X} {f : Y ⟶ X} (h : Resolves π D f)
include h

lemma proper_comp : IsProper (f ≫ π) :=
  have := h.projective
  IsProjective.isProper _

lemma projective_map [IsSeparated π] : IsProjective f :=
  have := h.projective
  IsProjective.of_comp f π

lemma proper [IsSeparated π] : IsProper f :=
  have := h.projective_map
  IsProjective.isProper _

lemma geomIntegral [GeometricallyIntegral π] : GeometricallyIntegral (f ≫ π) :=
  have := h.integral
  have := h.proper_comp
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  h.birat.geomIntegral _

lemma baseChange [GeometricallyIntegral π]
    {i : Sp K ⟶ Sp k} {π' : X' ⟶ Sp K} {p : X' ⟶ X} {f' : Y' ⟶ X'} {q : Y' ⟶ Y}
    (h₁ : IsPullback p π' π i) (h₂ : IsPullback q f' f p) :
    Resolves π' (p ⁻¹' D) f' := by
  have := h.integral
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := h.geomIntegral
  have : Flat p := MorphismProperty.of_isPullback h₁.flip inferInstance
  have h₃ := h₂.paste_vert h₁
  refine ⟨GeometricallyIntegral.geometrically_isIntegral _ _ _ h₃,
    IsProjective.of_isPullback h₃ h.projective, h.birat.baseChange h₂, ?_⟩
  change SNC _ ((f' ≫ p) ⁻¹' D)
  rw [← h₂.w]
  change SNC _ (q ⁻¹' (f ⁻¹' D))
  exact h.snc.baseChange h₃

end Resolves

/-- A map meeting the isomorphism locus of a proper morphism lifts from an integral
proper birational modification of its domain. -/
lemma exists_birat_lift (a : X' ⟶ X) [IsProper a]
    (f : Y ⟶ X) [IsIntegral Y] [IsLocallyNoetherian Y]
    (h : ∃ y, f y ∈ isoLocus a) :
    ∃ (Y' : Scheme) (b : Y' ⟶ Y) (g : Y' ⟶ X'),
      IsIntegral Y' ∧ IsProper b ∧ Birat b ∧ g ≫ a = b ≫ f := by
  let U := f ⁻¹ᵁ isoLocus a
  have : Nonempty (U : Scheme) := Set.Nonempty.to_subtype h
  obtain ⟨g, hg, -⟩ := existsUnique_lift_of_range_subset_isoLocus (f := a) (U.ι ≫ f)
    (by rintro _ ⟨y, rfl⟩; exact y.2)
  obtain ⟨j, hj, -⟩ := (IsPullback.of_hasPullback f a).exists_lift _ _ hg.symm
  have := Opens.isDominant_ι (U.isOpen.dense h)
  have : QuasiCompact (j ≫ pullback.fst f a) := by rw [hj]; infer_instance
  have : QuasiCompact j := .of_comp j (pullback.fst f a)
  have := isIntegral_of_isOpenImmersion U.ι
  have := isIntegral_image j
  refine ⟨_, j.imageι ≫ pullback.fst _ _, j.imageι ≫ pullback.snd _ _,
    inferInstance, inferInstance, ?_, by rw [Category.assoc, Category.assoc, pullback.condition]⟩
  apply Birat.of_dominant_section (i := j.toImage) (j := U.ι)
  rwa [← Category.assoc, Scheme.Hom.toImage_imageι]

/-- Resolve the graph of a lift so the reduced inverse image of the boundary is SNC. -/
lemma exists_resolves_lift [CharZero k] (a : X' ⟶ X) [IsProper a]
    (f : Y ⟶ X) (π : Y ⟶ Sp k) [IsIntegral Y] [IsProper π]
    {D : Set Y} (hD : IsClosed D) (hD' : D ≠ Set.univ)
    (h : ∃ y, f y ∈ isoLocus a) :
    ∃ (Y' : Scheme) (b : Y' ⟶ Y) (g : Y' ⟶ X'),
      Resolves π D b ∧ g ≫ a = b ≫ f := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨Z, b, g, _, _, hb, e⟩ := exists_birat_lift a f h
  have := hb.surjective
  obtain ⟨Y', p, hp⟩ := exists_resolves (b ≫ π) (hD.preimage b.continuous)
    (fun e ↦ hD' (b.surjective.preimage_injective e))
  refine ⟨Y', p ≫ b, p ≫ g, ⟨hp.integral, ?_, hp.birat.comp hb, ?_⟩, ?_⟩
  · rw [Category.assoc]
    exact hp.projective
  · rw [Category.assoc]
    exact hp.snc
  · rw [Category.assoc, Category.assoc, e]

/-- Two log resolutions have a common log resolution, obtained from the closure of the graph. -/
lemma Resolves.common [CharZero k] {π : X ⟶ Sp k} [IsSeparated π]
    {D : Set X} {a : Y ⟶ X} {a' : Y' ⟶ X}
    (ha : Resolves π D a) (ha' : Resolves π D a') :
    ∃ (Z : Scheme) (b : Z ⟶ Y) (b' : Z ⟶ Y'),
      Resolves (a ≫ π) (a ⁻¹' D) b ∧ Resolves (a' ≫ π) (a' ⁻¹' D) b' ∧
      b ≫ a = b' ≫ a' := by
  have := ha.integral
  have := ha'.integral
  have := ha.proper_comp
  have := ha.birat.isDominant
  have := ha'.proper
  have : Nonempty X := Nonempty.map a inferInstance
  obtain ⟨Z, b, b', hb, e⟩ := exists_resolves_lift a' a (a ≫ π) ha.snc.isClosed
    (Set.nonempty_compl.mp ha.snc.dense_compl.nonempty)
    (a.denseRange.exists_mem_open (isoLocus a').isOpen ha'.birat.dense_isoLocus.nonempty)
  refine ⟨Z, b, b', hb, ⟨hb.integral, ?_, ?_, ?_⟩, e.symm⟩
  · rw [← Category.assoc, e, Category.assoc]
    exact hb.projective
  · apply ha'.birat.cancel_right
    rw [e]
    exact hb.birat.comp ha.birat
  · change SNC _ ((b' ≫ a') ⁻¹' D)
    rw [← Category.assoc, e, Category.assoc]
    exact hb.snc

end Geometry
end AbcDConjecture.Vojta
