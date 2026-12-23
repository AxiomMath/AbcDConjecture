/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Smooth.SNCDefs
public import AbcDConjecture.Transcendence.Geo.Ideal.Smooth

/-! # Basic properties of relative strict normal crossings

Local predicate `f.SNCAt x D`, stability and locality of `f.SNC D`.
Includes an affine criterion, Cartier property and a basic spreading-out lemma.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture

open AbcDConjecture _root_.AlgebraicGeometry
open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.Hom

open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Hom

open IdealSheafData

universe u

variable {X Y S T : Scheme.{u}} {ι κ : Type*}

abbrev active (x : X) (D : ι → X.IdealSheafData) :=
  {i // x ∈ (D i).support}

/-- Relative strict normal crossings at a point. -/
structure SNCAt (f : X ⟶ S) (x : X) (D : ι → X.IdealSheafData) : Prop where
  finite : Finite ι
  fgAt (i : ι) : FGAt x (D i).stalk
  coord : ∃ z : active x D → X.presheaf.stalk x, f.Coord x z ∧
    ∀ i : active x D, (D i).stalk x = Ideal.span {z i}

variable {f : X ⟶ S} {x : X} {D : ι → X.IdealSheafData}

lemma SNC.sncAt (h : f.SNC D) (x : X) : f.SNCAt x D :=
  ⟨h.finite, fun i ↦ (h.fg i).fgAt x, h.coord x⟩

lemma SNCAt.smoothAt (h : f.SNCAt x D) : f.SmoothAt x :=
  let ⟨_, hc, _⟩ := h.coord
  hc.smoothAt

lemma snc_iff [Finite ι] : f.SNC D ↔ ∀ x, f.SNCAt x D :=
  ⟨SNC.sncAt, fun h ↦ ⟨inferInstance,
    smooth_iff_forall_smoothAt.mpr (fun x ↦ (h x).smoothAt),
    fun i ↦ fg_iff.mpr (fun x ↦ (h x).fgAt i), fun x ↦ (h x).coord⟩⟩

lemma sncAt_empty [IsEmpty ι] : f.SNCAt x D ↔ f.SmoothAt x :=
  ⟨SNCAt.smoothAt, fun h ↦
    ⟨inferInstance, isEmptyElim, isEmptyElim, coord_empty.mpr h, isEmptyElim⟩⟩

lemma snc_empty [IsEmpty ι] : f.SNC D ↔ Smooth f := by
  simp only [snc_iff, sncAt_empty, smooth_iff_forall_smoothAt]

private lemma fg_inactive {I : X.IdealSheafData} (hi : x ∉ I.support) :
    FGAt x I.stalk := by
  have ht : I.stalk x = ⊤ :=
    not_ne_iff.mp ((mem_support_iff_stalk_ne_top I).not.mp hi)
  exact (fgAt_top x).congr (((I.qcAt_stalk x).eventually_top ht).mono fun _ ↦ Eq.symm)

lemma SNCAt.of_coord [Finite ι] (fg : ∀ i : active x D, FGAt x (D i).stalk)
    {z : κ → X.presheaf.stalk x} (hc : f.Coord x z)
    {e : active x D → κ} (he : Function.Injective e)
    (hz : ∀ i : active x D, (D i).stalk x = Ideal.span {z (e i)}) :
    f.SNCAt x D := by
  refine ⟨inferInstance, fun i ↦ ?_, _, hc.restrict he, hz⟩
  by_cases hi : x ∈ (D i).support
  · exact fg ⟨i, hi⟩
  · exact fg_inactive hi

variable {E : κ → X.IdealSheafData}

lemma SNCAt.of_stalk_eq [Finite κ] (h : f.SNCAt x D)
    (fg : ∀ i : active x E, FGAt x (E i).stalk)
    {e : active x E → ι} (he : Function.Injective e)
    (heq : ∀ i : active x E, (E i).stalk x = (D (e i)).stalk x) :
    f.SNCAt x E := by
  obtain ⟨z, hc, hz⟩ := h.coord
  have ha (i : active x E) : x ∈ (D (e i)).support := by
    rw [mem_support_iff_stalk_ne_top, ← heq, ← mem_support_iff_stalk_ne_top]
    exact i.property
  exact of_coord fg hc (e := fun i ↦ ⟨_, ha i⟩)
    (fun _ _ hij ↦ he (congrArg Subtype.val hij)) fun i ↦ (heq i).trans (hz ⟨_, ha i⟩)

lemma SNCAt.of_eventually_eq [Finite κ] (h : f.SNCAt x D)
    {e : active x E → ι} (he : Function.Injective e)
    (heq : ∀ i : active x E, ∀ᶠ y in 𝓝 x, (E i).stalk y = (D (e i)).stalk y) :
    f.SNCAt x E :=
  h.of_stalk_eq (fun i ↦ (h.fgAt _).congr ((heq i).mono fun _ ↦ Eq.symm))
    he fun i ↦ (heq i).self_of_nhds

lemma SNCAt.restrict (h : f.SNCAt x D) {e : κ → ι} (he : Function.Injective e) :
    f.SNCAt x (D ∘ e) := by
  have := h.finite
  have := Finite.of_injective _ he
  exact h.of_eventually_eq (he.comp Subtype.val_injective) fun _ ↦ .of_forall fun _ ↦ rfl

lemma SNC.restrict (h : f.SNC D) {e : κ → ι} (he : Function.Injective e) :
    f.SNC (D ∘ e) := by
  have := h.finite
  have := Finite.of_injective _ he
  exact snc_iff.mpr fun x ↦ (h.sncAt x).restrict he

lemma SNCAt.exists_raw (h : f.SNCAt x D) :
    ∃ z : active x D → X.Raw,
      ∀ᶠ y in 𝓝 x, f.Coord y (fun i ↦ z i y) ∧
        (∀ i : active x D, X.RegAt y (z i) ∧ (D i).stalk y = Ideal.span {z i y}) ∧
        (∀ i, y ∈ (D i).support → x ∈ (D i).support) := by
  have := h.finite
  obtain ⟨t, hc, ht⟩ := h.coord
  choose z hz ez using fun i ↦ X.exists_regAt (t i)
  rw [← funext ez] at hc ht
  refine ⟨z, ?_⟩
  rw [eventually_and, eventually_and, eventually_all, eventually_all]
  refine ⟨hc.eventually z hz, fun i ↦ (hz i).eventually.and
    ((h.fgAt i).eventually_eq (fgAt_span_singleton (hz i)) (ht i)), fun i ↦ ?_⟩
  by_cases hx : x ∈ (D i).support
  · exact .of_forall fun _ _ ↦ hx
  · exact mem_of_superset ((D i).support.isClosed.isOpen_compl.mem_nhds hx)
      fun _ hy hy' ↦ (hy hy').elim

lemma SNCAt.eventually (h : f.SNCAt x D) : ∀ᶠ y in 𝓝 x, f.SNCAt y D := by
  have := h.finite
  obtain ⟨z, hz⟩ := h.exists_raw
  have hg := eventually_all.mpr fun i ↦ (h.fgAt i).eventually
  filter_upwards [hz, hg] with y hy hf
  let e (i : active y D) : active x D := ⟨i, hy.2.2 i i.property⟩
  exact of_coord (fun i ↦ hf i) hy.1 (e := e)
    (fun _ _ hij ↦ Subtype.ext (congrArg (fun i : active x D ↦ i.val) hij)) fun i ↦ (hy.2.1 (e i)).2

lemma isOpen_sncAt : IsOpen {x | f.SNCAt x D} :=
  isOpen_iff_mem_nhds.mpr fun _ ↦ SNCAt.eventually

variable {g : S ⟶ T}

variable {i : Y ⟶ X} {p : Y ⟶ T} {y : Y}

/-- Active labels for the pullback family. -/
def activeComap (i : Y ⟶ X) (y : Y) (D : ι → X.IdealSheafData) :
    active y (fun k ↦ (D k).comap i) ≃ active (i y) D :=
  Equiv.subtypeEquivRight fun k ↦ by rw [support_comap]; rfl

private lemma fg_comap {I : X.IdealSheafData} (h : FGAt (i y) I.stalk) :
    FGAt y (I.comap i).stalk :=
  (h.comap i y).congr (.of_forall fun _ ↦ (stalk_comap ..).symm)

lemma SNCAt.comap_of_coord (h : f.SNCAt (i y) D)
    (hc : ∀ z : active (i y) D → X.presheaf.stalk (i y),
      f.Coord (i y) z → p.Coord y ((i.stalkMap y).hom ∘ z)) :
    p.SNCAt y (fun k ↦ (D k).comap i) := by
  have := h.finite
  obtain ⟨z, hz, ez⟩ := h.coord
  refine of_coord (fun k ↦ fg_comap (h.fgAt k)) (hc z hz)
    (activeComap i y D).injective fun k ↦ ?_
  have hk : (D k).stalk (i y) = _ := ez (activeComap i y D k)
  rw [stalk_comap, hk, Ideal.map_span, Set.image_singleton]
  rfl

lemma SNCAt.precomp (h : f.SNCAt (i y) D) (hi : i.SmoothAt y) :
    (i ≫ f).SNCAt y (fun k ↦ (D k).comap i) :=
  h.comap_of_coord fun _ hc ↦ hc.precomp hi

lemma SNC.precomp (h : f.SNC D) (i : Y ⟶ X) [Smooth i] :
    (i ≫ f).SNC (fun k ↦ (D k).comap i) :=
  have := h.finite
  snc_iff.mpr fun y ↦ (h.sncAt (i y)).precomp (i.smoothAt y)

variable {j : T ⟶ S}

lemma SNCAt.baseChange (sq : IsPullback i p f j) (h : f.SNCAt (i y) D) :
    p.SNCAt y (fun k ↦ (D k).comap i) :=
  h.comap_of_coord fun _ hc ↦ hc.baseChange sq

lemma SNC.baseChange (sq : IsPullback i p f j) (h : f.SNC D) :
    p.SNC (fun k ↦ (D k).comap i) :=
  have := h.finite
  snc_iff.mpr fun y ↦ (h.sncAt (i y)).baseChange sq

lemma SNCAt.of_comap_bijective
    (h : p.SNCAt y (fun k ↦ (D k).comap i)) (hi : Function.Bijective (i.stalkMap y).hom)
    (fg : ∀ k, FGAt (i y) (D k).stalk)
    (hc : ∀ z : active (i y) D → X.presheaf.stalk (i y),
      p.Coord y ((i.stalkMap y).hom ∘ z) → f.Coord (i y) z) :
    f.SNCAt (i y) D := by
  obtain ⟨z, hz, ez⟩ := h.coord
  let e := (activeComap i y D).symm
  choose t et using fun k ↦ hi.surjective (z (e k))
  have et' : (i.stalkMap y).hom ∘ t = z ∘ e := funext et
  refine ⟨h.finite, fg, t, hc t (et'.symm ▸ hz.reindex e), fun k ↦ ?_⟩
  have hk : ((D k).comap i).stalk y = Ideal.span {z (e k)} := ez (e k)
  rw [← Ideal.comap_map_of_bijective _ hi (I := (D k).stalk _), ← stalk_comap, hk, ← et k,
    ← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_bijective _ hi]

lemma SNCAt.of_open (h : (i ≫ f).SNCAt y (fun k ↦ (D k).comap i)) [IsOpenImmersion i] :
    f.SNCAt (i y) D :=
  h.of_comap_bijective (ConcreteCategory.bijective_of_isIso (i.stalkMap y))
    (fun k ↦ (fgAt_comap_iff ..).mp (h.fgAt k)) fun _ hc ↦ hc.of_open

lemma sncAt_iff_open (i : Y ⟶ X) [IsOpenImmersion i] (y : Y) :
    f.SNCAt (i y) D ↔ (i ≫ f).SNCAt y (fun k ↦ (D k).comap i) :=
  ⟨fun h ↦ h.precomp (i.smoothAt y), fun h ↦ h.of_open⟩

lemma snc_iff_on [Finite ι] (U : X.Opens) :
    (U.ι ≫ f).SNC (fun k ↦ (D k).comap U.ι) ↔ ∀ x ∈ U, f.SNCAt x D := by
  rw [snc_iff]
  exact ⟨fun h x hx ↦ (h ⟨x, hx⟩).of_open, fun h y ↦
    (sncAt_iff_open ..).mp (h _ y.property)⟩

lemma SNCAt.nhds (h : f.SNCAt x D) :
    ∃ U : X.Opens, x ∈ U ∧ (U.ι ≫ f).SNC (fun k ↦ (D k).comap U.ι) :=
  have := h.finite
  ⟨⟨_, isOpen_sncAt⟩, h, (snc_iff_on _).mpr fun _ hy ↦ hy⟩

section Cartier

open MvPolynomial

variable {R A : Type*} [CommRing R] [CommRing A] {a : R →+* A} {z : ι → A}

lemma SNCAt.principal (h : f.SNCAt x D) (k : ι) :
    PrincipalCartier ((D k).stalk x) := by
  by_cases hk : (D k).stalk x = ⊤
  · exact hk.symm ▸ PrincipalCartier.top
  · let i : active x D := ⟨k, (mem_support_iff_stalk_ne_top _).mpr hk⟩
    obtain ⟨w, hw, ew⟩ := h.coord
    exact ⟨w i, hw.mem_nonZeroDivisors i, ew i⟩

lemma SNC.isCartier (h : f.SNC D) (k : ι) : (D k).IsCartier :=
  ⟨h.fg k, fun x ↦ (h.sncAt x).principal k⟩

end Cartier

def activeSum (x : X) (D : ι → X.IdealSheafData) (E : κ → X.IdealSheafData) :
    active x (Sum.elim D E) ≃ active x D ⊕ active x E where
  toFun
    | ⟨.inl k, h⟩ => .inl ⟨k, h⟩
    | ⟨.inr k, h⟩ => .inr ⟨k, h⟩
  invFun
    | .inl k => ⟨.inl k, k.property⟩
    | .inr k => ⟨.inr k, k.property⟩
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

variable {B : κ → S.IdealSheafData}

lemma SNCAt.comp (hf : f.SNCAt x D) (hg : g.SNCAt (f x) B) :
    (f ≫ g).SNCAt x (Sum.elim (fun k ↦ (B k).comap f) D) := by
  have := hf.finite
  have := hg.finite
  obtain ⟨z, hz, ez⟩ := hf.coord
  obtain ⟨w, hw, ew⟩ := hg.coord
  let a := activeComap f x B
  refine of_coord ?_ (hz.comp (hw.reindex a)) (activeSum ..).injective ?_
  · rintro ⟨k | k, _⟩
    · exact fg_comap (hg.fgAt k)
    · exact hf.fgAt k
  · rintro ⟨k | k, h⟩
    · have hk : (B k).stalk (f x) = _ := ew (a ⟨k, h⟩)
      change ((B k).comap f).stalk x = _
      rw [stalk_comap, hk, Ideal.map_span, Set.image_singleton]
      rfl
    · exact ez ⟨k, h⟩

lemma SNC.comp (hf : f.SNC D) (hg : g.SNC B) :
    (f ≫ g).SNC (Sum.elim (fun k ↦ (B k).comap f) D) :=
  have := hf.finite
  have := hg.finite
  snc_iff.mpr fun x ↦ (hf.sncAt x).comp (hg.sncAt (f x))

section spread

/-! Descent through morphisms inducing isomorphisms on stalks,
for spreading out the SNC property. -/

open Scheme.pt

variable {A : Type u} [CommRing A] [IsLocalRing A]

lemma faithfullyFlat_mapOs (f : X ⟶ S) [Flat f] (x : X) :
    (f.stalkMap x).hom.FaithfullyFlat := by
  let := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap _ _
  have : IsLocalHom (algebraMap (S.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

lemma bijective_mapOs_flat (f : X ⟶ S) [Flat f] [SurjectiveOnStalks f] (x : X) :
    Function.Bijective (f.stalkMap x).hom :=
  ⟨(f.faithfullyFlat_mapOs x).injective, SurjectiveOnStalks.stalkMap_surjective f x⟩

end spread

end AlgebraicGeometry.Scheme.Hom

end AbcDConjecture
