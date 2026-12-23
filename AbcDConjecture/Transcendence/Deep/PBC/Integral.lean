/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Left lifting against integral morphisms

The map to the relative normalization has the left lifting property against integral
morphisms. For quasi-compact, quasi-separated morphisms this property is stable under
smooth base change and implies that the maps on sections have integrally closed image.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Transcendence

open AlgebraicGeometry CategoryTheory Limits

universe u

variable {X Y Z : Scheme.{u}}

/-- Left lifting property against integral morphisms. In the qcqs case this
says the codomain is already relatively normal in the domain. -/
def IntegralLLP (f : X ⟶ Y) : Prop :=
  MorphismProperty.llp (@IsIntegralHom) f

namespace IntegralLLP

variable {f : X ⟶ Y}

theorem comp {g : Y ⟶ Z} (hf : IntegralLLP f) (hg : IntegralLLP g) :
    IntegralLLP (f ≫ g) := by
  let := MorphismProperty.llp_isMultiplicative (T := @IsIntegralHom.{u})
  exact (MorphismProperty.llp (@IsIntegralHom)).comp_mem f g hf hg

theorem of_isIso (f : X ⟶ Y) [IsIso f] : IntegralLLP f :=
  MorphismProperty.llp_of_isIso _ _

theorem lift (hf : IntegralLLP f) {V W : Scheme.{u}} {i : V ⟶ W} [IsIntegralHom i]
    {a : X ⟶ V} {b : Y ⟶ W} (h : a ≫ i = f ≫ b) :
    ∃ g, f ≫ g = a ∧ g ≫ i = b := by
  have := hf i inferInstance
  have sq : CommSq a f i b := ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

theorem mk (h : ∀ {Z : Scheme.{u}} (i : Z ⟶ Y) [IsIntegralHom i]
    (a : X ⟶ Z), a ≫ i = f → ∃ g, f ≫ g = a ∧ g ≫ i = 𝟙 _) :
    IntegralLLP f := by
  intro V W i hi
  constructor
  intro a b sq
  obtain ⟨g, hg, hg'⟩ := h (pullback.snd i b) (pullback.lift a f sq.w) (pullback.lift_snd ..)
  exact ⟨⟨⟨g ≫ pullback.fst .., by rw [← Category.assoc, hg]; exact pullback.lift_fst ..,
    by rw [Category.assoc, pullback.condition, ← Category.assoc, hg', Category.id_comp]⟩⟩⟩

section

variable (f) [QuasiCompact f] [QuasiSeparated f]

/-- The map to the relative normalization lifts against integral morphisms. -/
theorem toNormalization : IntegralLLP f.toNormalization := by
  apply mk
  intro Z i hi a ha
  have e : f = a ≫ i ≫ f.fromNormalization := by
    rw [← Category.assoc, ha, Scheme.Hom.toNormalization_fromNormalization]
  refine ⟨f.normalizationDesc _ _ e, f.toNormalization_normalizationDesc .., ?_⟩
  apply Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization
  · rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, ha, Category.comp_id]
  · rw [Category.assoc, Scheme.Hom.normalizationDesc_comp]
  · rw [Category.id_comp]

theorem iff_isIso : IntegralLLP f ↔ IsIso f.fromNormalization := by
  constructor
  · intro h
    obtain ⟨g, hg, hg'⟩ := h.lift (a := f.toNormalization)
      (i := f.fromNormalization) (b := 𝟙 _) (by simp)
    refine ⟨g, ?_, hg'⟩
    apply Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization <;> simp [hg, hg']
  · intro h
    exact f.toNormalization_fromNormalization ▸
      (toNormalization f).comp (of_isIso f.fromNormalization)

variable {f}

theorem pullback_snd (h : IntegralLLP f) (p : Z ⟶ Y) [Smooth p] :
    IntegralLLP (pullback.snd f p) := by
  rw [iff_isIso] at h ⊢
  rw [← f.normalizationPullback_snd p]
  infer_instance

theorem base_change (h : IntegralLLP f) {W : Scheme.{u}} {i : W ⟶ X} {f' : W ⟶ Z}
    {p : Z ⟶ Y} [Smooth p] (sq : IsPullback i f' f p) :
    IntegralLLP f' := by
  rw [← sq.isoPullback_hom_snd]
  exact (of_isIso _).comp (h.pullback_snd p)

end

theorem lifting_appTop (h : IntegralLLP f) {A B : CommRingCat.{u}} (i : A ⟶ B)
    (hi : i.hom.IsIntegral) : HasLiftingProperty i f.appTop :=
  ((ΓSpec.adjunction.hasLiftingProperty_iff f i.op).mpr
    (h (Spec.map i) (IsIntegralHom.SpecMap_iff.mpr hi))).unop

private theorem ic_of_lifting (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (h : ∀ {B : CommRingCat.{u}} (i : CommRingCat.of R ⟶ B), i.hom.IsIntegral →
      HasLiftingProperty i (CommRingCat.ofHom (algebraMap R S))) :
    IsIntegrallyClosedIn R S := by
  let T := integralClosure R S
  let i := CommRingCat.ofHom (algebraMap R T)
  have := h i (algebraMap_isIntegral_iff.mpr inferInstance)
  have sq : CommSq (𝟙 _) i (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom T.val.toRingHom) := ⟨by rw [Category.id_comp]; rfl⟩
  refine isIntegrallyClosedIn_iff.mpr ⟨?_, ?_⟩
  · intro x y hxy
    have linv (r : R) : sq.lift (i r) = r :=
      ConcreteCategory.congr_hom sq.fac_left r
    rw [← linv x, ← linv y, show i x = i y from Subtype.ext hxy]
  · intro x hx
    let y : T := ⟨x, hx⟩
    exact ⟨sq.lift y, ConcreteCategory.congr_hom sq.fac_right y⟩

theorem restrict [QuasiCompact f] [QuasiSeparated f] (h : IntegralLLP f) (U : Y.Opens) :
    IntegralLLP (f ∣_ U) :=
  h.base_change (isPullback_morphismRestrict f U).flip

theorem lifting_app [QuasiCompact f] [QuasiSeparated f] (h : IntegralLLP f) (V : Y.Opens)
    {A B : CommRingCat.{u}} (i : A ⟶ B) (hi : i.hom.IsIntegral) :
    HasLiftingProperty i (f.app V) := by
  have e := arrowResLEAppIso f V (f ⁻¹ᵁ V) le_rfl
  rw [f.resLE_eq_morphismRestrict, f.appLE_eq_app] at e
  exact (HasLiftingProperty.iff_of_arrow_iso_right i e).mp ((h.restrict V).lifting_appTop i hi)

/-- For a qcqs map with `IntegralLLP`, the map on sections over any open is injective
and its image is integrally closed in the target ring. -/
theorem ic_app [QuasiCompact f] [QuasiSeparated f] (h : IntegralLLP f) (V : Y.Opens) :
    letI := (f.app V).hom.toAlgebra
    IsIntegrallyClosedIn Γ(Y, V) Γ(X, f ⁻¹ᵁ V) :=
  letI := (f.app V).hom.toAlgebra
  ic_of_lifting _ _ (fun i hi => h.lifting_app V i hi)

end IntegralLLP
end AbcDConjecture.Transcendence
