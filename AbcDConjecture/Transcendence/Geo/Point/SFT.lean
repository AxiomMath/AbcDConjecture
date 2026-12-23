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
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Separated schemes of finite type over a base

The category `SFT S` consists of separated schemes of finite type over `S`
and morphisms commuting with the structure maps to `S`.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.AlgebraicGeometry

universe u

variable {X S Y Z : Scheme.{u}}
variable {R : Type u} [CommRing R]

/-- Separated and of finite type. -/
@[mk_iff] class IsSFT (f : X ⟶ S) : Prop extends
  IsSeparated f, QuasiCompact f, LocallyOfFiniteType f

/-- Identity morphisms are separated and of finite type. -/
instance : IsSFT (𝟙 S) where

/-- Composites of separated morphisms of finite type are separated and of finite type. -/
instance (f : X ⟶ Y) (g : Y ⟶ Z) [IsSFT f] [IsSFT g] : IsSFT (f ≫ g) where

/-- The base change of `f` along `g` is separated and of finite type if `f` is. -/
instance (f : X ⟶ S) (g : Y ⟶ S) [IsSFT f] : IsSFT (pullback.snd f g) where

/-- The base change of `g` along `f` is separated and of finite type if `g` is. -/
instance (f : X ⟶ S) (g : Y ⟶ S) [IsSFT g] : IsSFT (pullback.fst f g) where

/-- The property `IsSFT` contains identities and is closed under composition. -/
instance : MorphismProperty.IsMultiplicative @IsSFT where
  id_mem _ := inferInstance
  comp_mem _ _ _ _ := inferInstance

/-- The property `IsSFT` is preserved by base change. -/
instance : MorphismProperty.IsStableUnderBaseChange @IsSFT where
  of_isPullback h hf :=
    { toIsSeparated := MorphismProperty.of_isPullback (P := @IsSeparated) h hf.toIsSeparated
      toQuasiCompact := MorphismProperty.of_isPullback (P := @QuasiCompact) h hf.toQuasiCompact
      toLocallyOfFiniteType :=
        MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) h hf.toLocallyOfFiniteType }

/-- Being separated and of finite type is Zariski-local on the target. -/
instance : IsZariskiLocalAtTarget @IsSFT.{u} := by
  have : MorphismProperty.RespectsIso @IsSFT.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : IsZariskiLocalAtTarget @QuasiCompact.{u} :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
  have : IsZariskiLocalAtTarget @LocallyOfFiniteType.{u} :=
    @HasRingHomProperty.instIsZariskiLocalAtTarget _ _
      instHasRingHomPropertyLocallyOfFiniteTypeFiniteType
  refine IsZariskiLocalAtTarget.mk' (P := @IsSFT) ?_ ?_
  · intro X Y f U hf
    exact
      { toIsSeparated := IsZariskiLocalAtTarget.restrict (P := @IsSeparated) hf.toIsSeparated U
        toQuasiCompact := IsZariskiLocalAtTarget.restrict (P := @QuasiCompact) hf.toQuasiCompact U
        toLocallyOfFiniteType :=
          IsZariskiLocalAtTarget.restrict (P := @LocallyOfFiniteType) hf.toLocallyOfFiniteType U }
  · intro X Y f ι U hU H
    exact
      { toIsSeparated := IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsSeparated) U hU
          (fun i => (H i).toIsSeparated)
        toQuasiCompact := IsZariskiLocalAtTarget.of_iSup_eq_top (P := @QuasiCompact) U hU
          (fun i => (H i).toQuasiCompact)
        toLocallyOfFiniteType :=
          IsZariskiLocalAtTarget.of_iSup_eq_top (P := @LocallyOfFiniteType) U hU
            (fun i => (H i).toLocallyOfFiniteType) }

/-- If `f ≫ g` is separated and of finite type and `g` is quasi-separated, so is `f`. -/
lemma IsSFT.of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsSFT (f ≫ g)]
    [QuasiSeparated g] : IsSFT f where
  toIsSeparated := IsSeparated.of_comp f g
  toQuasiCompact := QuasiCompact.of_comp f g
  toLocallyOfFiniteType := locallyOfFiniteType_of_comp f g

/-- Point over a base point. -/
abbrev Scheme.Hom.fiberPt (π : X ⟶ S) (s : Scheme.pt S R) :=
  {x : Scheme.pt X R // Scheme.Hom.pt π x = s}

/-- Separated schemes of finite type over S. -/
structure SFT (S : Scheme.{u}) where
  /-- The underlying scheme. -/
  X : Scheme.{u}
  /-- The structure morphism to the base. -/
  π : X ⟶ S
  /-- The structure morphism is separated and of finite type. -/
  [sft : IsSFT π]

/-- Separated schemes of finite type over the spectrum of a ring. -/
abbrev SchFT (R : Type u) [CommRing R] := SFT (Sp R)

namespace SFT

attribute [instance] sft

/-- Point of an SFT scheme over a base point. -/
abbrev pt (A : SFT S) (s : Scheme.pt S R) := Scheme.Hom.fiberPt A.π s

/-- A morphism of separated schemes of finite type commuting with the maps to the base. -/
structure Hom (A B : SFT S) where
  /-- The underlying morphism of schemes. -/
  hom : A.X ⟶ B.X
  /-- The underlying morphism commutes with the two structure morphisms. -/
  over : hom ≫ B.π = A.π

variable {A B C : SFT S}

/-- A morphism over the base is determined by its underlying scheme morphism. -/
lemma Hom.ext' (f g : Hom A B) (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Identities and composition in `SFT S` are those of the underlying schemes. -/
instance : Category (SFT S) where
  Hom := Hom
  id A := ⟨𝟙 A.X, Category.id_comp _⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Category.assoc, g.over, f.over]⟩
  id_comp f := Hom.ext' _ _ (Category.id_comp _)
  comp_id f := Hom.ext' _ _ (Category.comp_id _)
  assoc f g h := Hom.ext' _ _ (Category.assoc _ _ _)

/-- Two morphisms in `SFT S` with the same underlying morphism are equal. -/
@[ext] lemma Hom.ext {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  Hom.ext' f g h

/-- The underlying morphism of an identity is the identity of the underlying scheme. -/
@[simp] lemma id_hom : (𝟙 A : A ⟶ A).hom = 𝟙 A.X := rfl

/-- The underlying morphism of a composite is the composite of the underlying morphisms. -/
@[simp] lemma comp_hom (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

attribute [reassoc (attr := simp)] Hom.over

/-- A morphism in `SFT S` is separated and of finite type as a scheme morphism. -/
instance (f : A ⟶ B) : IsSFT f.hom := by
  have : IsSFT (f.hom ≫ B.π) := by
    rw [f.over]
    exact A.sft
  exact IsSFT.of_comp _ B.π

variable {s : Scheme.pt S R}

/-- A morphism in `SFT S` preserves the image of a point in the base. -/
@[simp] lemma Hom.pt_over (f : A ⟶ B) (x : Scheme.pt A.X R) :
    Scheme.Hom.pt B.π (Scheme.Hom.pt f.hom x) = Scheme.Hom.pt A.π x := by
  rw [← Scheme.pt.pt_comp, f.over]

/-- The induced map on points above a fixed point of the base. -/
def Hom.pt (f : A ⟶ B) (x : A.pt s) : B.pt s :=
  ⟨Scheme.Hom.pt f.hom x.val, (f.pt_over _).trans x.property⟩

/-- The identity fixes each point over the base point. -/
@[simp] lemma pt_id (x : A.pt s) : (𝟙 A : A ⟶ A).pt x = x :=
  Subtype.ext (Scheme.pt.pt_id _)

/-- The action on points over the base point preserves composition. -/
@[simp] lemma pt_comp (f : A ⟶ B) (g : B ⟶ C) (x : A.pt s) :
    (f ≫ g).pt x = g.pt (f.pt x) :=
  Subtype.ext (Scheme.pt.pt_comp _ _ _)

/-- Forget the structure map and retain the underlying scheme. -/
@[simps] def forget (S : Scheme.{u}) : SFT S ⥤ Scheme where
  obj := SFT.X
  map := Hom.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A morphism in `SFT S` is determined by its image under the forgetful functor. -/
instance : (forget S).Faithful := ⟨Hom.ext⟩

/-- An isomorphism in `SFT S` induces an isomorphism of schemes. -/
instance (f : A ⟶ B) [IsIso f] : IsIso f.hom :=
  inferInstanceAs (IsIso ((forget S).map f))

/-- A morphism in `SFT S` is an isomorphism if its underlying morphism is. -/
theorem isIso_of_hom (f : A ⟶ B) [IsIso f.hom] : IsIso f :=
  ⟨⟨⟨inv f.hom, by rw [← f.over, IsIso.inv_hom_id_assoc]⟩,
    Hom.ext (IsIso.hom_inv_id _), Hom.ext (IsIso.inv_hom_id _)⟩⟩

/-- The forgetful functor from `SFT S` reflects isomorphisms. -/
instance : (forget S).ReflectsIsomorphisms :=
  ⟨fun f h => @isIso_of_hom _ _ _ f h⟩

/-- The underlying morphism of an inverse is the inverse of the underlying morphism. -/
@[simp] lemma inv_hom (f : A ⟶ B) [IsIso f] : (inv f).hom = inv f.hom :=
  (forget S).map_inv f

/-- An isomorphism of the underlying schemes over the base induces an isomorphism in `SFT S`. -/
@[simps] def isoMk (e : A.X ≅ B.X) (he : e.hom ≫ B.π = A.π) : A ≅ B where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, by rw [← he, e.inv_hom_id_assoc]⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- Following the underlying forward map by the underlying inverse gives the identity. -/
@[reassoc (attr := simp)] lemma hom_inv_hom (e : A ≅ B) :
    e.hom.hom ≫ e.inv.hom = 𝟙 _ := by rw [← comp_hom, e.hom_inv_id, id_hom]

/-- Following the underlying inverse by the underlying forward map gives the identity. -/
@[reassoc (attr := simp)] lemma inv_hom_hom (e : A ≅ B) :
    e.inv.hom ≫ e.hom.hom = 𝟙 _ := by rw [← comp_hom, e.inv_hom_id, id_hom]

/-- Applying an isomorphism and then its inverse leaves a point unchanged. -/
@[simp] lemma hom_inv_pt (e : A ≅ B) (x : A.pt s) :
    e.inv.pt (e.hom.pt x) = x := by rw [← pt_comp, e.hom_inv_id, pt_id]

/-- Applying the inverse of an isomorphism and then the isomorphism leaves a point unchanged. -/
@[simp] lemma inv_hom_pt (e : A ≅ B) (x : B.pt s) :
    e.hom.pt (e.inv.pt x) = x := by rw [← pt_comp, e.inv_hom_id, pt_id]

end SFT

end AbcDConjecture.AlgebraicGeometry
