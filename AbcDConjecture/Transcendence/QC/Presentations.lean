/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.ModSh.Sections
public import AbcDConjecture.Transcendence.Geo.ModSh.Sub
public import AbcDConjecture.Transcendence.Geo.ModSh.TopMap
public import AbcDConjecture.Transcendence.Geo.QC.Free
public import AbcDConjecture.Transcendence.ModSh.Comparison
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Generators and presentations are categorical

Generation and presentation on an open have categorical interpretations after restriction to that
open.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC.Bridge

open CategoryTheory Limits

section Abstract
variable {C : Type*} [Category* C]

/-- A quotient. -/
def QuotientOf (M A : C) : Prop := ∃ f : A ⟶ M, Epi f

/-- A presentation by two objects (generators, relations). -/
def PresentedBy [HasZeroMorphisms C] (M A B : C) : Prop :=
  ∃ f : B ⟶ A, ∃ g : A ⟶ M, ∃ h : f ≫ g = 0,
    Nonempty (IsColimit (CokernelCofork.ofπ _ h))

variable {D : Type*} [Category* D]

variable {M A B : C} {M' A' B' : D}

lemma QuotientOf.map (h : QuotientOf M A) (e : C ≌ D)
    (m : e.functor.obj M ≅ M') (a : e.functor.obj A ≅ A') :
    QuotientOf M' A' := by
  obtain ⟨g, _⟩ := h
  exact ⟨a.inv ≫ e.functor.map g ≫ m.hom, inferInstance⟩

variable [HasZeroMorphisms C] [HasZeroMorphisms D]

lemma PresentedBy.ofIso (h : PresentedBy M A B) {M' A' B' : C}
    (m : M ≅ M') (a : A ≅ A') (b : B ≅ B') :
    PresentedBy M' A' B' := by
  obtain ⟨f, g, w, ⟨hc⟩⟩ := h
  exact ⟨b.inv ≫ f ≫ a.hom, a.inv ≫ g ≫ m.hom, by simp [reassoc_of% w],
    ⟨IsCokernel.ofIso f hc _ b a m (by simp) (a.hom_inv_id_assoc _)⟩⟩

lemma PresentedBy.map (h : PresentedBy M A B) (e : C ≌ D)
    (m : e.functor.obj M ≅ M') (a : e.functor.obj A ≅ A') (b : e.functor.obj B ≅ B') :
    PresentedBy M' A' B' := by
  obtain ⟨f, g, w, ⟨hc⟩⟩ := h
  refine ofIso ?_ m a b
  exact ⟨_, _, _, ⟨isColimitCoforkMapOfIsColimit' e.functor w hc⟩⟩

end Abstract

open ModSh
open scoped RingSh.Realization

universe u
variable {X : Type} [TopologicalSpace X] {R : RingSh.{0, u} (TopSite X)}
variable {M N P : ModSh.{0, u, u} R}

abbrev hom (f : M.Hom N) : M ⟶ N := f

lemma hom_ext {f g : M.Hom N} (e : ∀ x y, f x y = g x y) : f = g := by ext; apply e

variable {I J : Type u} {U : Set X}

/-! ## The restricted free module represents a coproduct -/

variable (R U)

end QC.Bridge
end AbcDConjecture.Transcendence
