/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Topos.Assoc
public import AbcDConjecture.Transcendence.Geo.Topos.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.Push
public import AbcDConjecture.Transcendence.Geom.AbelianSheaves
public import AbcDConjecture.Transcendence.ToposInterop.AbelianSheaves
public import AbcDConjecture.Transcendence.ToposInterop.Sheaves
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.NatTrans
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Whiskering
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic

/-!
# Chart maps

If a geometric map is presented by a functor on charts, this
functor is continuous. Identify the induced direct image (by
evaluation on charts) and inverse image (mate).
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

open CategoryTheory

namespace ToposInterop

variable {C₁ C₂ D₁ D₂ : Type*}
variable [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
variable {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁}
variable {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂}
variable (a : L₁ ⊣ R₁) (b : L₂ ⊣ R₂)
variable {F : C₁ ⥤ C₂} {G : D₁ ⥤ D₂}
variable (e : R₁ ⋙ F ≅ G ⋙ R₂)

def leftAdjointMap : F ⋙ L₂ ⟶ L₁ ⋙ G :=
  (mateEquiv a b).symm e.hom

lemma leftAdjointMap_adj {X : C₁} {Y : D₁} (f : L₁.obj X ⟶ Y) :
    (b.homEquiv (F.obj X) (G.obj Y)) ((leftAdjointMap a b e).app X ≫ G.map f) =
      F.map ((a.homEquiv X Y) f) ≫ e.hom.app Y := by
  rw [b.homEquiv_unit, a.homEquiv_unit, F.map_comp, R₂.map_comp,
    Category.assoc, show F.map (R₁.map f) ≫ e.hom.app Y =
      e.hom.app _ ≫ R₂.map (G.map f) from e.hom.naturality f,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (fun t => t ≫ R₂.map (G.map f)) (unit_mateEquiv_symm a b e.hom X).symm

variable [F.Full] [F.Faithful] [G.IsEquivalence]

instance : IsIso (leftAdjointMap a b e) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  have H (Y : D₁) : Function.Bijective
      (fun f : G.obj (L₁.obj X) ⟶ G.obj Y => (leftAdjointMap a b e).app X ≫ f) := by
    have hf : Function.Bijective (F.map : (X ⟶ R₁.obj Y) → _) :=
      ⟨F.map_injective, F.map_surjective⟩
    have hg : Function.Bijective (G.map : (L₁.obj X ⟶ Y) → _) :=
      ⟨G.map_injective, G.map_surjective⟩
    rw [← hg.of_comp_iff, ← (b.homEquiv (F.obj X) (G.obj Y)).bijective.of_comp_iff']
    simp only [Function.comp_def, leftAdjointMap_adj]
    exact (e.app Y).homToEquiv.bijective.comp (hf.comp (a.homEquiv X Y).bijective)
  rw [isIso_iff_coyoneda_map_bijective]
  intro Y
  let i := G.objObjPreimageIso Y
  rw [← i.homToEquiv.bijective.of_comp_iff]
  change Function.Bijective (fun f => (leftAdjointMap a b e).app X ≫ f ≫ i.hom)
  simp only [← Category.assoc]
  exact i.homToEquiv.bijective.comp (H _)

def leftAdjointComparison : F ⋙ L₂ ≅ L₁ ⋙ G :=
  asIso (leftAdjointMap a b e)

end ToposInterop

namespace Geom

open scoped ToposInterop
open Opposite

universe u v w

variable {S : Site.{u}} {T : Site.{v}}

/-- Chart-level witness that a geometric map induces the usual map on
sheaves for a given functor on charts. The given sections identify
the two inverse images of each representable. -/
structure Models (f : Geom S T) (F : T.Obj ⥤ S.Obj) where
  sec (U : T.Obj) : (f.over U).Sec (F.obj U)
  bijective (U : T.Obj) (p : S.pt) : Function.Bijective (sec U p)
  natural {U V : T.Obj} (i : U ⟶ V) (p : S.pt) (x : S.ptOver (F.obj U) p) :
    T.map i (f p) (sec U p x) = sec V p (S.map (F.map i) p x)

namespace Models

variable {f : Geom S T} {F : T.Obj ⥤ S.Obj}
variable (m : Models f F)
variable {A : S.pt → Type*} {a : Sheets A}

def eval (U : T.Obj) (s : (f.pushSheets a).Sec U) : a.Sec (F.obj U) :=
  (f.fromPushSec s).comp (m.sec U)

lemma eval_app (U : T.Obj) (s : (f.pushSheets a).Sec U)
    (p : S.pt) (x : S.ptOver (F.obj U) p) :
    m.eval U s p x = f.counit a p (s (f p) (m.sec U p x)) :=
  rfl

lemma eval_res {U V : T.Obj} (i : U ⟶ V) (s : (f.pushSheets a).Sec V) :
    m.eval U (s.res i) = (m.eval V s).res (F.map i) := by
  ext
  simp only [eval_app, Sheets.Hom.res_app, m.natural]

lemma bijective_eval (U : T.Obj) : Function.Bijective (m.eval (a := a) U) := by
  constructor
  · intro s t e
    rw [← f.pushSec_fromPushSec s, ← f.pushSec_fromPushSec t]
    congr 1
    ext p x
    obtain ⟨x, rfl⟩ := (m.bijective U p).surjective x
    exact congrArg (fun v : a.Sec (F.obj U) => v p x) e
  · intro s
    let e p := Equiv.ofBijective _ (m.bijective U p)
    let t : (f.over U).Hom (S.chart (F.obj U)) :=
      ⟨fun p => (e p).symm,
       fun _ _ h => (m.sec U).map.reflect (fun p => (m.bijective U p).injective)
         (h.congr fun p _ => ((e p).apply_symm_apply _).symm)⟩
    refine ⟨f.pushSec (s.comp t), ?_⟩
    ext p x
    exact congrArg (s p) ((e p).symm_apply_apply x)

variable {J : GrothendieckTopology S.Obj} {K : GrothendieckTopology T.Obj}
variable (h : S.topology = J) (k : T.topology = K)

end Models
end Geom
end AbcDConjecture.Transcendence
