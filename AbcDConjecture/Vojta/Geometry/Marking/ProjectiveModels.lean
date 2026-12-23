/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Vojta.Geometry.Marking.GenericInclusions
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import AbcDConjecture.Transcendence.Geo.Point.Density
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Vojta.Comparison.Projective
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Topology.Irreducible

/-! # Marked projective closures

The schematic closure of a projective embedding along a flat quasi-compact monomorphism
is a model. Over the generic point of a geometrically integral base, the model is itself
geometrically integral over the ground field. Taking the closure of a closed subset on
the generic fibre marks the model without changing that subset on the fibre.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AbcDConjecture.AlgebraicGeometry (IsProjective PSpace)

namespace AbcDConjecture.Vojta.Geometry.Mark

variable {X Y Z : Scheme.{0}}

private lemma isIntegral_of_schemeDominant (f : X ⟶ Y)
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f] [IsIntegral X] : IsIntegral Y := by
  have := IsSchemeTheoreticallyDominant.isReduced f
  have : IrreducibleSpace Y := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← f.denseRange.closure_eq, ← Set.image_univ]
    exact (((irreducibleSpace_def X).mp inferInstance).image _ f.continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private lemma geomIntegral_of_schemeDominant (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f] [IsIntegral Z] [Subsingleton Z]
    (h : GeometricallyIntegral (f ≫ g)) : GeometricallyIntegral g := by
  constructor
  intro K _ z P fst snd hp
  have : Flat fst := MorphismProperty.of_isPullback hp.flip inferInstance
  have := h.geometrically_isIntegral _ _ _ ((IsPullback.of_hasPullback f _).paste_vert hp)
  exact isIntegral_of_schemeDominant (pullback.snd f fst)

private lemma exists_dense_field (X : Scheme.{0}) [IsIntegral X] :
    ∃ (k : Type) (_ : Field k) (i : Spec (.of k) ⟶ X),
      IsSchemeTheoreticallyDominant i ∧ QuasiCompact i := by
  refine ⟨X.functionField, inferInstance, X.fromSpecStalk (genericPoint X), ?_, ?_⟩
  · have h : IsGenericInclusion (K := X.functionField) (X.fromSpecStalk (genericPoint X)) :=
      ⟨Iso.refl _, Category.id_comp _⟩
    have := h.isDominant
    exact .of_isDominant _
  · exact ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩

/-- The nonempty source of a flat quasi-compact monomorphism into an integral scheme is
integral. -/
lemma isIntegral_of_flatMono (f : X ⟶ Y) [Flat f] [Mono f] [QuasiCompact f]
    [IsIntegral Y] [Nonempty X] : IsIntegral X := by
  obtain ⟨k, _, i, _, _⟩ := exists_dense_field Y
  have : Nonempty ↥(pullback f i) := (pullback.fst f i).denseRange.nonempty
  have : Surjective (pullback.snd f i) := ⟨Function.surjective_to_subsingleton _⟩
  have := Flat.isIso_of_surjective_of_mono (pullback.snd f i)
  have := isIntegral_of_schemeDominant (inv (pullback.snd f i))
  exact isIntegral_of_schemeDominant (pullback.fst f i)

/-- A flat geometrically integral morphism over an integral scheme has integral source. -/
lemma isIntegral_of_flatGeomIntegral (f : X ⟶ Y) [Flat f] [GeometricallyIntegral f]
    [IsIntegral Y] : IsIntegral X := by
  obtain ⟨k, _, i, _, _⟩ := exists_dense_field Y
  have := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd f i)
  exact isIntegral_of_schemeDominant (pullback.fst f i)

private lemma geomIntegral_precomp (f : X ⟶ Y) (g : Y ⟶ Z) [GeometricallyIntegral g]
    (h : ∀ {K : Type} [Field K] (z : Spec (.of K) ⟶ Z), [IsIntegral (pullback g z)] →
        IsIntegral (pullback f (pullback.fst g z))) : GeometricallyIntegral (f ≫ g) := by
  constructor
  intro K _ z P fst snd hp
  have := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd g z)
  have := h z
  have hp' := (IsPullback.of_hasPullback f _).paste_vert (IsPullback.of_hasPullback g z)
  exact isIntegral_of_schemeDominant (hp'.isoPullback ≪≫ hp.isoPullback.symm).hom

/-- Geometric integrality is preserved by composition if the first morphism is flat. -/
lemma geomIntegral_comp (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f] [GeometricallyIntegral f]
    [GeometricallyIntegral g] : GeometricallyIntegral (f ≫ g) :=
  geomIntegral_precomp f g (fun _ _ => isIntegral_of_flatGeomIntegral (pullback.snd _ _))

/-- Over a one-point base, restricting to a nonempty flat quasi-compact subscheme preserves
geometric integrality. -/
lemma geomIntegral_precomp_flatMono_singleton (f : X ⟶ Y) (g : Y ⟶ Z)
    [Flat f] [Mono f] [QuasiCompact f] [GeometricallyIntegral g]
    [Nonempty X] [Subsingleton Z] : GeometricallyIntegral (f ≫ g) := by
  apply geomIntegral_precomp
  intro K _ z _
  have : Surjective z := ⟨Function.surjective_to_subsingleton _⟩
  have := (pullback.fst f (pullback.fst g z)).surjective.nonempty
  exact isIntegral_of_flatMono (pullback.snd _ _)

end AbcDConjecture.Vojta.Geometry.Mark

namespace AbcDConjecture.Vojta.Geometry.IsGenericInclusion

/-- The generic inclusion of a geometrically integral scheme over a one-point base is
geometrically integral over that base. -/
lemma geomIntegral_comp {K : Type} [Field K] {C S : Scheme.{0}} [IsIntegral C]
    {i : Spec (.of K) ⟶ C} (hi : IsGenericInclusion i) (g : C ⟶ S)
    [GeometricallyIntegral g] [Subsingleton S] : GeometricallyIntegral (i ≫ g) := by
  have := hi.isPreimmersion
  have := hi.flat
  have : QuasiCompact i := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  exact Mark.geomIntegral_precomp_flatMono_singleton i g

end AbcDConjecture.Vojta.Geometry.IsGenericInclusion

namespace AbcDConjecture.Vojta.Geometry.Mark

/-- The schematic closure of a projective embedding over a flat quasi-compact monomorphism
is a projective model. Pulling it back recovers the given source. -/
lemma projective_model {T X S : Scheme.{0}} (u : S ⟶ T) [Mono u] [Flat u]
    [QuasiCompact u] (f : X ⟶ S) [IsProjective f] :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ T) (d : X ⟶ Y), IsProjective q ∧
      IsPullback d f q u ∧ IsSchemeTheoreticallyDominant d := by
  obtain ⟨ι, _, g, h⟩ := IsProjective.embedding (f := f)
  let P := T ⨯ PSpace ι
  let b : X ⟶ P := prod.lift (f ≫ u) g
  let a : P ⟶ T := prod.fst
  have e : b ≫ a = f ≫ u := prod.lift_fst ..
  have : IsProjective a := by
    refine ⟨⟨ι, ‹_›, prod.snd, ?_⟩⟩
    rw [show prod.lift a prod.snd = 𝟙 P from prod.lift_fst_snd]
    infer_instance
  have : IsProper f := IsProjective.isProper f
  have : IsProper a := IsProjective.isProper a
  have : QuasiCompact (b ≫ a) := by rw [e]; infer_instance
  have : QuasiCompact b := QuasiCompact.of_comp b a
  refine ⟨b.image, b.imageι ≫ a, b.toImage,
    IsProjective.comp_isClosedImmersion b.imageι a, ?_, inferInstance⟩
  apply AbcDConjecture.AlgebraicGeometry.Scheme.Hom.isPullback_toImage_of_lift_closed b f a u e
  exact AbcDConjecture.AlgebraicGeometry.IsClosedImmersion.of_comp_sep _
    (prod.lift (pullback.snd a u) (pullback.fst a u ≫ prod.snd)) _ _
    (prod.lift_fst ..) (by
      simpa [b, pullback.lift_fst_assoc, pullback.lift_snd, prod.lift_snd] using h)

/-- A projective geometrically integral scheme over the function field of a geometrically
integral base admits a projective model, geometrically integral over the ground field.
A given closed set on the generic fibre is the preimage of a closed set on the model. -/
lemma geom_model {k K : Type} [Field k] [Field K]
    {C X : Scheme.{0}} [IsIntegral C] (c : C ⟶ Spec (.of k)) [GeometricallyIntegral c]
    {i : Spec (.of K) ⟶ C} (hi : IsGenericInclusion i)
    (x : X ⟶ Spec (.of K)) [GeometricallyIntegral x] [IsProjective x]
    {D : Set X} (hD : IsClosed D) :
    ∃ (Z : Scheme.{0}) (π : Z ⟶ C) (j : X ⟶ Z) (F : Set Z),
      IsProjective π ∧ GeometricallyIntegral (π ≫ c) ∧ IsDominant j ∧
      IsPullback j x π i ∧ IsClosed F ∧ j ⁻¹' F = D := by
  have := hi.isPreimmersion
  have := hi.flat
  have : QuasiCompact i := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  obtain ⟨Z, π, j, hp, sq, hd⟩ := projective_model i x
  have : QuasiCompact j := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip ‹_›
  refine ⟨Z, π, j, closure (j '' D), hp, ?_, inferInstance, sq, isClosed_closure, ?_⟩
  · have := hi.geomIntegral_comp c
    apply geomIntegral_of_schemeDominant j
    rw [← Category.assoc, sq.w, Category.assoc]
    exact geomIntegral_comp x (i ≫ c)
  · have : IsPreimmersion j := MorphismProperty.of_isPullback (P := @IsPreimmersion) sq.flip ‹_›
    exact (j.isEmbedding.closure_eq_preimage_closure_image D).symm.trans hD.closure_eq

end AbcDConjecture.Vojta.Geometry.Mark
