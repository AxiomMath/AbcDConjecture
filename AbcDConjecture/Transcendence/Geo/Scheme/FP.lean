/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import Mathlib.Tactic.MkIffOfInductiveProp
import AbcDConjecture.Transcendence.Deep.Primitive.ValPair

/-! # Morphisms of finite presentation

A morphism is of finite presentation if it is locally of finite presentation,
quasi-compact and quasi-separated.
-/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory Limits

universe u

namespace AbcDConjecture.AlgebraicGeometry

variable {X Y Z : _root_.AlgebraicGeometry.Scheme.{u}}

/-- Finite presentation (including quasi-separatedness). -/
@[mk_iff]
class IsFP (f : X ⟶ Y) : Prop extends
    QuasiCompact f, QuasiSeparated f, LocallyOfFinitePresentation f

attribute [instance 100]
  IsFP.toQuasiCompact IsFP.toQuasiSeparated IsFP.toLocallyOfFinitePresentation

namespace IsFP

lemma eq_inf : @IsFP =
    (@QuasiCompact ⊓ (@QuasiSeparated ⊓ @LocallyOfFinitePresentation)
     : MorphismProperty _root_.AlgebraicGeometry.Scheme.{u}) := by
  ext X Y f
  exact isFP_iff f

instance isStableUnderBaseChange : MorphismProperty.IsStableUnderBaseChange @IsFP.{u} := by
  rw [eq_inf]
  let h := MorphismProperty.IsStableUnderBaseChange.inf
    (P := @QuasiSeparated.{u}) (Q := @LocallyOfFinitePresentation.{u})
  exact @MorphismProperty.IsStableUnderBaseChange.inf _ _ @QuasiCompact _ inferInstance h

instance : IsFP (𝟙 X) where

instance (f : X ⟶ Y) (g : Y ⟶ Z) [IsFP f] [IsFP g] : IsFP (f ≫ g) where

instance : MorphismProperty.IsMultiplicative @IsFP where
  id_mem _ := inferInstance
  comp_mem _ _ _ _ := inferInstance

instance isZariskiLocalAtTarget : IsZariskiLocalAtTarget @IsFP.{u} := by
  rw [eq_inf]
  have hqc : IsZariskiLocalAtTarget @QuasiCompact.{u} :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
  have hqs : IsZariskiLocalAtTarget @QuasiSeparated.{u} :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      instHasAffinePropertyQuasiSeparatedQuasiSeparatedSpaceCarrierCarrierCommRingCat
  have hfp : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    @HasRingHomProperty.instIsZariskiLocalAtTarget _ _
      instHasRingHomPropertyLocallyOfFinitePresentationFinitePresentation
  exact @MorphismProperty.IsLocalAtTarget.inf _ _ _ _ _ hqc
    (@MorphismProperty.IsLocalAtTarget.inf _ _ _ _ _ hqs hfp)

instance (f : X ⟶ Z) (g : Y ⟶ Z) [IsFP g] : IsFP (pullback.fst f g) where

instance (f : X ⟶ Z) (g : Y ⟶ Z) [IsFP f] : IsFP (pullback.snd f g) where

/-- Cancel a quasi-separated, locally finite type morphism on the right. -/
lemma of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsFP (f ≫ g)]
    [QuasiSeparated g] [LocallyOfFiniteType g] : IsFP f where
  toQuasiCompact := QuasiCompact.of_comp f g
  toQuasiSeparated := QuasiSeparated.of_comp f g
  toLocallyOfFinitePresentation := _root_.AlgebraicGeometry.LocallyOfFinitePresentation.of_comp f g

instance : MorphismProperty.HasOfPostcompProperty @IsFP @IsFP where
  of_postcomp f g _ _ := of_comp f g

end IsFP

end AbcDConjecture.AlgebraicGeometry
