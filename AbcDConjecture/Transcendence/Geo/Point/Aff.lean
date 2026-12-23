/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Cart
public import Mathlib.RingTheory.FiniteStability

/-! # Affine SFT schemes -/

@[expose] public section
noncomputable section

namespace AbcDConjecture

open AbcDConjecture _root_.AlgebraicGeometry
open CategoryTheory
universe u

namespace AlgebraicGeometry.SFT

variable (R A B C : Type u) [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra.FiniteType R A] [Algebra.FiniteType R B]
  [Algebra.FiniteType R C]

/-- Affine SFT scheme of a finite type algebra. -/
abbrev aff : SchFT R where
  X := Sp A
  π := Sp.map (algebraMap R A)
  sft := {
    toIsSeparated := by infer_instance
    toQuasiCompact := by infer_instance
    toLocallyOfFiniteType := by
      rw [Sp.map, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
  }

variable {R A B C}

def affMap (f : A →ₐ[R] B) : aff R B ⟶ aff R A where
  hom := Sp.map f.toRingHom
  over := by
    change Sp.map _ ≫ Sp.map _ = Sp.map _
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext f.commutes)

@[simp] lemma affMap_id : affMap (AlgHom.id R A) = 𝟙 _ :=
  Hom.ext Sp.map_id

lemma affMap_comp (g : B →ₐ[R] C) (f : A →ₐ[R] B) :
    affMap (g.comp f) = affMap g ≫ affMap f :=
  Hom.ext (Sp.map_comp g.toRingHom f.toRingHom)

def affPre (f : aff R B ⟶ aff R A) : A →ₐ[R] B where
  toRingHom := Sp.pre f.hom
  commutes' r := by
    have : (Sp.pre f.hom).comp (algebraMap R A) = algebraMap R B := by
      rw [← Sp.pre_map ((Sp.pre _).comp _), Sp.map_comp, Sp.map_pre]
      change Sp.pre (f.hom ≫ (aff R A).π) = _
      rw [f.over]
      exact Sp.pre_map _
    exact DFunLike.congr_fun this r

@[simp] lemma affMap_pre (f : aff R B ⟶ aff R A) : affMap (affPre f) = f :=
  Hom.ext (Sp.map_pre _)

@[simp] lemma affPre_map (f : A →ₐ[R] B) : affPre (affMap f) = f :=
  AlgHom.toRingHom_injective (Sp.pre_map _)

@[simps] def affIso (e : A ≃ₐ[R] B) : aff R B ≅ aff R A where
  hom := affMap e.toAlgHom
  inv := affMap e.symm.toAlgHom
  hom_inv_id := by
    rw [← affMap_comp, ← affMap_id]
    exact congrArg affMap (AlgHom.ext e.apply_symm_apply)
  inv_hom_id := by
    rw [← affMap_comp, ← affMap_id]
    exact congrArg affMap (AlgHom.ext e.symm_apply_apply)

open scoped TensorProduct

lemma _root_.AbcDConjecture.AlgebraicGeometry.Sp.pb_tensor (R S T : Type u)
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] :
    IsPullback (Sp.map (algebraMap S (S ⊗[R] T)))
      (Sp.map Algebra.TensorProduct.includeRight.toRingHom)
      (Sp.map (algebraMap R S)) (Sp.map (algebraMap R T)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R S T)

variable (S : Type u) [CommRing S] [Algebra R S]

end AlgebraicGeometry.SFT

end AbcDConjecture
