/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Topology.Sober

/-! # Generic inclusions

An inclusion of the generic point of an integral scheme identifies its function field with that of
the source. Factoring through a flat quasi-compact monomorphism is characterized by its range.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.Vojta.Geometry

variable {K : Type} [Field K] {C : Scheme.{0}} [IsIntegral C]

/-- Inclusion of the generic point, including its full residue field. -/
def IsGenericInclusion (i : Spec (.of K) ⟶ C) : Prop :=
  ∃ e : Spec (.of K) ≅ Spec C.functionField, e.hom ≫ C.fromSpecStalk (genericPoint C) = i

/-- A morphism factors through a flat quasi-compact monomorphism if its range is contained in
that of the monomorphism. -/
lemma exists_lift_flat_mono {X Y Z : Scheme.{0}} (f : X ⟶ Y)
    [Flat f] [QuasiCompact f] [Mono f] (g : Z ⟶ Y)
    (h : Set.range g ⊆ Set.range f) : ∃ e, e ≫ f = g := by
  -- The projection to `Z` is a surjective flat quasi-compact monomorphism, hence an iso.
  have : Surjective (pullback.fst g f) := by
    constructor
    rw [← Set.range_eq_univ, Scheme.Pullback.range_fst]
    exact Set.preimage_eq_univ_iff.mpr h
  have := Flat.isIso_of_surjective_of_mono (pullback.fst g f)
  exact ⟨inv (pullback.fst g f) ≫ pullback.snd g f,
    by rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

private lemma flat_fromSpecStalk {X : Scheme.{0}} (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  have h := hU.isLocalization_stalk ⟨x, hx⟩
  have : Flat (Spec.map (X.presheaf.germ U x hx)) := Flat.SpecMap_iff.mpr
    (@IsLocalization.flat _ _ _ _ (X.presheaf.germ U x hx).hom.toAlgebra _ h)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk]
  infer_instance

namespace IsGenericInclusion

variable {i : Spec (.of K) ⟶ C}

lemma isPreimmersion (h : IsGenericInclusion i) : IsPreimmersion i := by
  obtain ⟨e, rfl⟩ := h
  infer_instance

lemma flat (h : IsGenericInclusion i) : Flat i := by
  obtain ⟨e, rfl⟩ := h
  have := flat_fromSpecStalk (genericPoint C)
  infer_instance

private lemma singleton : Subsingleton (Spec C.functionField) :=
  inferInstanceAs (Subsingleton (Spec (.of (C.functionField : Type))))

lemma apply_eq (h : IsGenericInclusion i) (x : Spec (.of K)) : i x = genericPoint C := by
  obtain ⟨e, rfl⟩ := h
  have := singleton (C := C)
  rw [Scheme.Hom.comp_apply,
    show e.hom x = IsLocalRing.closedPoint _ from Subsingleton.elim ..,
    Scheme.fromSpecStalk_closedPoint]

lemma range_eq (h : IsGenericInclusion i) : Set.range i = {genericPoint C} := by
  ext x
  simp [h.apply_eq, eq_comm]

lemma isDominant (h : IsGenericInclusion i) : IsDominant i := by
  refine ⟨?_⟩
  unfold DenseRange
  rw [h.range_eq]
  exact dense_iff_closure_eq.mpr (genericPoint_spec _)

/-- A dominant monomorphism from the spectrum of a field is a generic inclusion. -/
lemma of_isDominant (i : Spec (.of K) ⟶ C) [IsDominant i] [Mono i] : IsGenericInclusion i := by
  let f : Spec C.functionField ⟶ C := C.fromSpecStalk (genericPoint C)
  have := singleton (C := C)
  have : IsIntegral (Spec C.functionField) :=
    inferInstanceAs (IsIntegral (Spec (.of (C.functionField : Type))))
  have : Flat f := flat_fromSpecStalk (genericPoint C)
  have : Mono f := inferInstanceAs (Mono (C.fromSpecStalk (genericPoint C)))
  have : QuasiCompact f := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  obtain ⟨e, he⟩ := exists_lift_flat_mono f i (by
    rintro _ ⟨x, rfl⟩
    have : i x = genericPoint C := by
      apply ((genericPoint_spec _).eq _).symm
      rw [IsGenericPoint,
        show ({i x} : Set C) = Set.range i by
          ext
          simp [eq_comm, Subsingleton.elim (α := Spec (.of K)) _ x]]
      exact i.denseRange.closure_range
    rw [this]
    exact ⟨_, Scheme.fromSpecStalk_closedPoint ..⟩)
  have : Mono e := mono_of_mono_fac he
  have : Surjective e := ⟨Function.surjective_to_subsingleton _⟩
  have := Flat.isIso_of_surjective_of_mono e
  exact ⟨asIso e, he⟩

end IsGenericInclusion

end AbcDConjecture.Vojta.Geometry
