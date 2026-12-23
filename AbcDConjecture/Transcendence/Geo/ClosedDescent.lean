/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Aff
import AbcDConjecture.Transcendence.Geo.Point.Density
public import AbcDConjecture.Transcendence.MixedTate.AV.Galois
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Galois descent for closed subschemes, especially in projective space
-/

open CategoryTheory Limits
namespace AbcDConjecture.Transcendence.Geo

open AbcDConjecture AbcDConjecture.AlgebraicGeometry _root_.AlgebraicGeometry

universe u
variable {X Y : Scheme.{u}}

/-- A map from an affine scheme factors through a closed subscheme if it does so
after a jointly injective family of changes of coordinate rings. -/
public theorem lifts_closed_joint {R : Type u} [CommRing R] (y : Spec (.of R) ⟶ Y)
    (i : X ⟶ Y) [IsClosedImmersion i]
    {J : Type*} {B : J → Type u} [∀ j, CommRing (B j)]
    (φ : ∀ j, R →+* B j) (hz : ∀ r, (∀ j, φ j r = 0) → r = 0)
    (h : ∀ j, ∃ x, x ≫ i = Spec.map (CommRingCat.ofHom (φ j)) ≫ y) :
    ∃ x, x ≫ i = y := by
  let f := pullback.fst y i
  have : IsIso f := by
    apply IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
    apply Scheme.IdealSheafData.ext_of_isAffine
    rw [Scheme.Hom.ker_apply]
    apply le_bot_iff.mp
    intro r hr
    change f.appTop r = 0 at hr
    change r = 0
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom).injective
    rw [map_zero]
    apply hz
    intro j
    obtain ⟨x,hx⟩ := h j
    have eq : pullback.lift _ _ hx.symm ≫ f = Spec.map (CommRingCat.ofHom (φ j)) :=
      pullback.lift_fst ..
    change ((Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (φ j)) r = 0
    rw [← Scheme.ΓSpecIso_naturality, ← eq, Scheme.Hom.comp_appTop, Category.assoc,
      CommRingCat.comp_apply, hr, map_zero]
  exact ⟨inv f ≫ pullback.snd _ _, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed K]

local notation "β" => Sp.map (algebraMap k K)

-- Variant of the joint epimorphism calculation in Galois, for lifting.
open Algebra.TensorProduct in
private lemma lifts_family {R : Type u} [CommRing R] (p : Sp R ⟶ Sp K) :
    ∃ (Z : Scheme.{u}) (l : Z ⟶ Sp K) (r : Z ⟶ Sp R) (g : (K ≃ₐ[k] K) → (Sp R ⟶ Z)),
      IsPullback l r β (p ≫ β) ∧
      (∀ σ, g σ ≫ l = p ≫ Sp.map σ.toAlgHom.toRingHom) ∧
      (∀ σ, g σ ≫ r = 𝟙 _) ∧
      ∀ {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (y : Z ⟶ Y),
        (∀ σ, ∃ x, x ≫ i = g σ ≫ y) → ∃ x, x ≫ i = y := by
  obtain ⟨φ,rfl⟩ : ∃ φ, Sp.map φ = p :=
    ⟨_, congrArg Scheme.pt.hom (Sp.pt_toRingHom ⟨p⟩)⟩
  let := (φ.comp (algebraMap k K)).toAlgebra
  let j : K →ₐ[k] R := ⟨φ, fun _ => rfl⟩
  let G (σ : K ≃ₐ[k] K) := lift (j.comp σ.toAlgHom) (AlgHom.id k R) (fun _ _ => Commute.all ..)
  rw [← Sp.map_comp]
  refine ⟨_,_,_,fun σ => Sp.map (G σ).toRingHom, Sp.pb_tensor k K R, ?_, ?_, ?_⟩
  · intro σ; beta_reduce
    rw [← Sp.map_comp, ← Sp.map_comp]
    have e : (G σ).comp includeLeft = j.comp σ.toAlgHom := lift_comp_includeLeft ..
    exact congrArg Sp.map (congrArg AlgHom.toRingHom e)
  · intro σ; beta_reduce
    rw [← Sp.map_comp, ← Sp.map_id]
    have e : (G σ).comp includeRight = AlgHom.id k R :=
      lift_comp_includeRight _ _ (fun _ _ => Commute.all ..)
    exact congrArg Sp.map (congrArg AlgHom.toRingHom e)
  · intro X Y i _ y
    exact lifts_closed_joint y i
      (fun σ => (G σ).toRingHom) (AbcDConjecture.Transcendence.Fields.tensor_zero_of_galois j)

/-- A Galois-invariant closed subscheme X ⊂ Y_K projecting
schematically densely to Y must be Y_K. -/
public theorem iso_closed_galois {Z : Scheme.{u}} {q : Y ⟶ Sp k}
    {b : Z ⟶ Y} {p : Z ⟶ Sp K} (h : IsPullback b p q β)
    (i : X ⟶ Z) [IsClosedImmersion i]
    [IsSchemeTheoreticallyDominant (i ≫ b)] [QuasiCompact (i ≫ b)]
    (hG : ∀ σ : K ≃ₐ[k] K, ∃ g : X ⟶ X,
      g ≫ i ≫ b = i ≫ b ∧ g ≫ i ≫ p = i ≫ p ≫ Sp.map σ.toAlgHom.toRingHom) :
    IsIso i := by
  have : Flat b := MorphismProperty.of_isPullback h.flip inferInstance
  let d := pullback.snd (i ≫ b) b
  suffices ∃ x, x ≫ i = d by
    obtain ⟨x,hx⟩ := this
    have : IsSchemeTheoreticallyDominant (x ≫ i) := by rw [hx]; unfold d; infer_instance
    have := IsSchemeTheoreticallyDominant.of_comp x i
    exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr i.ker_eq_bot
  let 𝒰 := (pullback (i ≫ b) b).affineCover
  have lifts (j : 𝒰.I₀) : ∃ l, l ≫ i = 𝒰.f j ≫ d := by
    let R := (pullback (i ≫ b) b).affineOpenCover.X j
    let t : Sp R ⟶ pullback (i ≫ b) b := 𝒰.f j
    let x := t ≫ pullback.fst _ _
    let y := t ≫ d
    have eq : x ≫ i ≫ b = y ≫ b := by simp [x,y,d,pullback.condition]
    obtain ⟨T,l,r,g,pb,gl,gr,joint⟩ := lifts_family (k := k) (x ≫ i ≫ p)
    obtain ⟨z,zb,zp⟩ := h.exists_lift (r ≫ x ≫ i ≫ b) l (by simp [h.w,pb.w])
    obtain ⟨z',hz⟩ := joint i z fun σ => by
      obtain ⟨a,ab,ap⟩ := hG σ
      refine ⟨x ≫ a, h.hom_ext ?_ ?_⟩
      · rw [Category.assoc, Category.assoc, ab, Category.assoc (g σ), zb,
          ← Category.assoc (g σ), gr, Category.id_comp]
      · simp [ap,zp,gl]
    obtain ⟨w,wl,wr⟩ := pb.exists_lift (y ≫ p) (𝟙 _) (by simpa [← h.w] using eq.symm =≫ q)
    refine ⟨w ≫ z', show (w ≫ z') ≫ i = y from ?_⟩
    rw [Category.assoc,hz]
    exact h.hom_ext
      (by rw [Category.assoc,zb,←Category.assoc,wr,Category.id_comp,eq])
      (by rw [Category.assoc,zp,wl])
  choose l hl using lifts
  have compat (j j' : 𝒰.I₀) : pullback.fst (𝒰.f j) (𝒰.f j') ≫ l j =
      pullback.snd _ _ ≫ l j' := by
    apply (cancel_mono i).mp
    simp only [Category.assoc, hl, pullback.condition_assoc]
  refine ⟨𝒰.glueMorphisms l compat, 𝒰.hom_ext _ _ fun j ↦ ?_⟩
  rw [← Category.assoc, 𝒰.ι_glueMorphisms, hl]

end AbcDConjecture.Transcendence.Geo
