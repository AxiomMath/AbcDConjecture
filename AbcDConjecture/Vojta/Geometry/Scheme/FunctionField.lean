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
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Stalk

/-!
# Functorial maps on function fields

A dominant map of integral schemes carries the generic point to the generic point. The induced map
on function fields commutes with specialization from local rings and with the action of the base
ring for a scheme over an affine base.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AbcDConjecture.Vojta.Geometry

variable {X Y Z : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]

/-- A dominant map of irreducible schemes preserves the generic point. -/
theorem genericPoint_map [IrreducibleSpace X] [IrreducibleSpace Y] (f : X ⟶ Y) [IsDominant f] :
    f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_range] at h
  exact h.eq (genericPoint_spec Y)

/-- Evaluation of scalars on the local ring of a point over an affine base. -/
def spOs (π : X ⟶ Spec (.of A)) (x : X) : A →+* X.presheaf.stalk x :=
  (Spec.preimage (X.fromSpecStalk x ≫ π)).hom

/-- Evaluation of scalars is the germ of the pullback of the corresponding global section. -/
theorem spOs_eq (π : X ⟶ Spec (.of A)) (x : X) :
    spOs π x = ((Scheme.ΓSpecIso (.of A)).inv ≫ π.appTop ≫ X.presheaf.germ ⊤ x trivial).hom := by
  unfold spOs
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk π, Spec.preimage_comp, Spec.preimage_map,
    Spec.fromSpecStalk_eq, Spec.preimage_map, Category.assoc]
  apply congrArg CommRingCat.Hom.hom
  exact (Scheme.ΓSpecIso (.of A)).inv ≫= π.germ_stalkMap ⊤ x trivial

variable [IsIntegral X]

/-- Evaluation of scalars at the generic point. -/
def spFn (π : X ⟶ Spec (.of A)) : A →+* X.functionField := spOs π (genericPoint X)

/-- The scalar map to the function field is given by pullback of global sections. -/
theorem spFn_eq (π : X ⟶ Spec (.of A)) [Nonempty (⊤ : X.Opens)] :
    spFn π = ((Scheme.ΓSpecIso (.of A)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom :=
  spOs_eq π (genericPoint X)

/-- The canonical morphism from the spectrum of the function field is dominant. -/
instance : IsDominant (X.fromSpecStalk (genericPoint X)) := by
  rw [isDominant_iff]
  intro x
  exact ((genericPoint_spec X).specializes trivial).mem_closed isClosed_closure
    (subset_closure ⟨_, Scheme.fromSpecStalk_closedPoint⟩)

private theorem specMap_toFn (x : X) :
    Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
      X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) :=
  Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)

/-- Local and generic evaluation of scalars agree under the canonical map to the function field. -/
theorem toFn_spOs (π : X ⟶ Spec (.of A)) (x : X) (a : A) :
    algebraMap (X.presheaf.stalk x) X.functionField (spOs π x a) = spFn π a := by
  have h := congrArg Spec.preimage (congrArg (· ≫ π) (specMap_toFn x))
  rw [Category.assoc, Spec.preimage_comp, Spec.preimage_map] at h
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a

/-- The induced homomorphism on function fields of a dominant scheme morphism. -/
def mapFn [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] : Y.functionField ⟶ X.functionField :=
  Y.presheaf.stalkSpecializes (Specializes.of_eq (genericPoint_map f)) ≫ f.stalkMap (genericPoint X)

/-- The map on function fields gives the induced map of generic points. -/
@[reassoc] theorem ptFn_comp [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] :
    X.fromSpecStalk (genericPoint X) ≫ f =
      Spec.map (mapFn f) ≫ Y.fromSpecStalk (genericPoint Y) := by
  rw [mapFn, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- Pulling back to a stalk and then to the function field agrees with first passing to the
function field and then pulling back. -/
theorem mapFn_toFn [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] (x : X) (a : Y.presheaf.stalk (f x)) :
    mapFn f (algebraMap (Y.presheaf.stalk (f x)) Y.functionField a) =
      algebraMap (X.presheaf.stalk x) X.functionField (f.stalkMap x a) := by
  let iX : X.presheaf.stalk x ⟶ X.functionField :=
    X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)
  let iY : Y.presheaf.stalk (f x) ⟶ Y.functionField :=
    Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes trivial)
  suffices h : iY ≫ mapFn f = f.stalkMap x ≫ iX from
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a
  apply Spec.map_injective
  apply (cancel_mono (Y.fromSpecStalk (f x))).mp
  rw [Spec.map_comp iY _, Spec.map_comp _ iX, Category.assoc, Category.assoc,
    Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc (Spec.map iX),
    show Spec.map iX ≫ X.fromSpecStalk x = _ from specMap_toFn x,
    show Spec.map iY ≫ Y.fromSpecStalk (f x) = _ from specMap_toFn (f x), ← ptFn_comp]

/-- The map on function fields respects scalars from the common affine base. -/
theorem spFn_comp [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] (π : Y ⟶ Spec (.of A)) (a : A) :
    spFn (f ≫ π) a = mapFn f (spFn π a) := by
  have h := congrArg Spec.preimage (congrArg (· ≫ π) (ptFn_comp f))
  rw [Category.assoc, Category.assoc, Spec.preimage_comp (Spec.map _) _, Spec.preimage_map] at h
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a

/-- Composition of dominant morphisms acts contravariantly on function fields. -/
theorem mapFn_comp [IsIntegral Y] [IsIntegral Z] (f : X ⟶ Y) [IsDominant f]
    (g : Y ⟶ Z) [IsDominant g] : mapFn (f ≫ g) = mapFn g ≫ mapFn f := by
  apply Spec.map_injective
  apply (cancel_mono (Z.fromSpecStalk (genericPoint Z))).mp
  rw [Spec.map_comp, Category.assoc, ← ptFn_comp, ← ptFn_comp, ← Category.assoc, ptFn_comp f,
    Category.assoc]

end AbcDConjecture.Vojta.Geometry
