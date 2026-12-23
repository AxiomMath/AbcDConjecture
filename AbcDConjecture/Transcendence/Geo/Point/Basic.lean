/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Category.Ring.Basic

/-!
# Points of a scheme

`Scheme.pt X A` is the type of `A`-valued points of `X`. For affine schemes these points
correspond to ring homomorphisms, via `Sp.ptEquiv`.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}
variable {R S A B C : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]

/-- The spectrum of an unbundled commutative ring. -/
abbrev Sp (R : Type u) [CommRing R] : Scheme.{u} := Spec (.of R)

/-- Induced morphism of schemes between spectra of unbundled rings. -/
def Sp.map (f : A →+* B) : Sp B ⟶ Sp A :=
  Spec.map (CommRingCat.ofHom f)

/-- The type of A-valued points of X; wraps a morphism from Spec A. -/
@[ext] structure Scheme.pt (X : Scheme.{u}) (A : Type u) [CommRing A] where
  /-- The morphism from the spectrum of the test ring. -/
  hom : Sp A ⟶ X

/-- The map on points induced by a morphism of schemes. -/
def Scheme.Hom.pt (f : X ⟶ Y) (x : Scheme.pt X A) : Scheme.pt Y A :=
  ⟨x.hom ≫ f⟩

/-- Action of ring maps on points of X. -/
def Scheme.pt.map (x : Scheme.pt X A) (f : A →+* B) : Scheme.pt X B :=
  ⟨Sp.map f ≫ x.hom⟩

namespace Sp

/-- The identity ring map induces the identity on its spectrum. -/
@[simp] theorem map_id : map (RingHom.id A) = 𝟙 (Sp A) :=
  Spec.map_id _

/-- The spectrum construction reverses composition of ring maps. -/
@[reassoc]
theorem map_comp (g : B →+* C) (f : A →+* B) :
    map (g.comp f) = map g ≫ map f :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)

/-- Extract the ring homomorphism corresponding to a morphism
between unbundled affine schemes. -/
def pre (f : Sp B ⟶ Sp A) : A →+* B :=
  Spec.homEquivRingHom f

/-- Recovering a ring map from its induced spectrum morphism gives the original map. -/
@[simp] theorem pre_map (f : A →+* B) : pre (map f) = f :=
  Spec.homEquivRingHom.apply_symm_apply f

/-- The ring map associated to a morphism of affine schemes induces that morphism. -/
@[simp] theorem map_pre (f : Sp B ⟶ Sp A) : map (pre f) = f :=
  Spec.homEquivRingHom.symm_apply_apply f

end Sp

namespace Scheme.pt

/-- The morphism underlying the image of a point is obtained by postcomposition. -/
lemma hom_pt (f : X ⟶ Y) (x : Scheme.pt X A) :
    (Scheme.Hom.pt f x).hom = x.hom ≫ f := rfl

/-- Change of test ring acts on the underlying morphism by precomposition. -/
lemma hom_map (x : Scheme.pt X A) (g : A →+* B) :
    (x.map g).hom = Sp.map g ≫ x.hom := rfl

/-- The identity scheme morphism fixes every point. -/
@[simp] lemma pt_id (x : Scheme.pt X A) : Scheme.Hom.pt (𝟙 X) x = x :=
  Scheme.pt.ext (Category.comp_id _)

/-- Composing scheme morphisms composes their actions on points. -/
@[simp] lemma pt_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Scheme.pt X A) :
    Scheme.Hom.pt (f ≫ g) x = Scheme.Hom.pt g (Scheme.Hom.pt f x) :=
  Scheme.pt.ext (Category.assoc x.hom f g).symm

/-- The action of a scheme morphism on points is natural in the test ring. -/
@[simp] lemma pt_map (f : X ⟶ Y) (x : Scheme.pt X A) (g : A →+* B) :
    Scheme.Hom.pt f (x.map g) = (Scheme.Hom.pt f x).map g :=
  Scheme.pt.ext (Category.assoc _ _ _)

/-- Changing the test ring by the identity leaves the point unchanged. -/
@[simp] lemma map_id (x : Scheme.pt X A) : x.map (RingHom.id A) = x := by
  apply Scheme.pt.ext
  rw [hom_map, Sp.map_id, Category.id_comp]

/-- Successive changes of test ring agree with change along their composite. -/
@[simp] lemma map_map (x : Scheme.pt X A) (f : A →+* B) (g : B →+* C) :
    (x.map f).map g = x.map (g.comp f) := by
  apply Scheme.pt.ext
  rw [hom_map, hom_map, hom_map, Sp.map_comp, Category.assoc]

end Scheme.pt

/-- The point of an affine scheme corresponding to a ring homomorphism. -/
def Sp.pt (f : R →+* A) : Scheme.pt (Sp R) A :=
  ⟨Sp.map f⟩

/-- The ring homomorphism corresponding to a point of an affine scheme. -/
def Scheme.pt.toRingHom (x : Scheme.pt (Sp R) A) : R →+* A :=
  Sp.pre x.hom

namespace Sp

/-- The point corresponding to a ring map is the spectrum morphism induced by that map. -/
lemma hom_pt (f : R →+* A) : (pt f).hom = map f := rfl

/-- A point of an affine scheme is recovered from its corresponding ring map. -/
@[simp] lemma pt_toRingHom (x : Scheme.pt (Sp R) A) : pt x.toRingHom = x :=
  Scheme.pt.ext (map_pre _)

/-- The ring map corresponding to a point constructed from a ring map is the original map. -/
@[simp] lemma toRingHom_pt (f : R →+* A) : (pt f).toRingHom = f :=
  pre_map _

/-- Changing the test ring of an affine point postcomposes its ring map. -/
@[simp] lemma pt_map (f : R →+* A) (g : A →+* B) :
    (pt f).map g = pt (g.comp f) :=
  Scheme.pt.ext (map_comp g f).symm

/-- Taking the image of an affine point under a spectrum morphism precomposes its ring map. -/
@[simp] lemma map_pt (g : R →+* S) (x : Scheme.pt (Sp S) A) :
    Scheme.Hom.pt (map g) x = pt (x.toRingHom.comp g) := by
  apply Scheme.pt.ext
  rw [Scheme.pt.hom_pt, hom_pt, map_comp]
  unfold Scheme.pt.toRingHom
  rw [map_pre]

/-- The ring map of an affine point after change of test ring is the corresponding composite. -/
@[simp] lemma toRingHom_map (x : Scheme.pt (Sp R) A) (g : A →+* B) :
    (x.map g).toRingHom = g.comp x.toRingHom := by
  rw [← pt_toRingHom x, pt_map, toRingHom_pt, toRingHom_pt]

/-- Points of an affine scheme are equivalent to ring maps out of its coordinate ring. -/
def ptEquiv : Scheme.pt (Sp R) A ≃ (R →+* A) where
  toFun := Scheme.pt.toRingHom
  invFun := pt
  left_inv := pt_toRingHom
  right_inv := toRingHom_pt

end Sp

end AbcDConjecture.AlgebraicGeometry
