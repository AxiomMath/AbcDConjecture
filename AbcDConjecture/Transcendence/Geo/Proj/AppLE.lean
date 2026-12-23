/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Universal property of affine opens

If `U` is an affine open of `Y`, a morphism `f : X ⟶ Y` landing in `U`
corresponds to a ring map `Γ(Y, U) ⟶ Γ(X, ⊤)` via `f.appLE`.

## Main results

* `IsAffineOpen.exists_appLE`: existence of the morphism from a ring map.
* `IsAffineOpen.appLE_hom_ext`: uniqueness of the morphism with a given ring map.
-/

public section

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}

namespace Scheme.Hom

/-- Pullback from the top open to the top open is the global sections map. -/
lemma appLE_top (f : X ⟶ Y) : f.appLE ⊤ ⊤ le_rfl = f.appTop :=
  f.appLE_eq_app

/-- Pulling back sections along `g` and then along `f` gives pullback along `f ≫ g`. -/
@[reassoc]
lemma appLE_appTop (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens) (h : ⊤ ≤ g ⁻¹ᵁ U) :
    g.appLE U ⊤ h ≫ f.appTop = (f ≫ g).appLE U ⊤ (fun _ _ ↦ h trivial) := by
  erw [← appLE_top, _root_.AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE]

/-- Pullback of a section along `g` and then along `f` agrees with pullback along `f ≫ g`. -/
lemma appLE_appTop_apply (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Z.Opens) (h : ⊤ ≤ g ⁻¹ᵁ U) (s : Γ(Z, U)) :
    f.appTop (g.appLE U ⊤ h s) = (f ≫ g).appLE U ⊤ (fun _ _ ↦ h trivial) s :=
  ConcreteCategory.congr_hom (appLE_appTop f g U h) s

/-- Equal morphisms induce equal pullback maps on sections. -/
lemma appLE_congr_hom {f g : X ⟶ Y} (e : f = g) {U V} (hf : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V (e ▸ hf) := by cases e; rfl

end Scheme.Hom

/-- Pullback along the open inclusion identifies the two descriptions of sections on the open. -/
lemma Scheme.Opens.topIso_inv_eq_appLE (U : Y.Opens) :
    U.topIso.inv = U.ι.appLE U ⊤ U.ι_preimage_self.ge := by
  rw [U.ι_appLE, _root_.AlgebraicGeometry.Scheme.Opens.topIso_inv]
  rfl

namespace Scheme.Opens

/-- Lift a map landing in `U`. -/
def liftHom (U : Y.Opens) (f : X ⟶ Y) (hf : ⊤ ≤ f ⁻¹ᵁ U) : X ⟶ U :=
  IsOpenImmersion.lift U.ι f (by rw [U.range_ι]; rintro _ ⟨x, rfl⟩; exact hf trivial)

/-- Composing the lift to an open with its inclusion recovers the original morphism. -/
@[reassoc (attr := simp)]
lemma liftHom_ι (U : Y.Opens) (f : X ⟶ Y) (hf : ⊤ ≤ f ⁻¹ᵁ U) :
    liftHom U f hf ≫ U.ι = f :=
  IsOpenImmersion.lift_fac ..

/-- The global sections map of the lift to `U` is pullback from `U` along the original morphism. -/
@[reassoc]
lemma topIso_inv_liftHom_appTop (U : Y.Opens) (f : X ⟶ Y) (hf : ⊤ ≤ f ⁻¹ᵁ U) :
    U.topIso.inv ≫ (liftHom U f hf).appTop = f.appLE U ⊤ hf := by
  rw [topIso_inv_eq_appLE, Scheme.Hom.appLE_appTop]
  exact Scheme.Hom.appLE_congr_hom (liftHom_ι ..) _

/-- The lift to `U` pulls back a section on `U` just as the original morphism does. -/
lemma topIso_inv_liftHom_appTop_apply (U : Y.Opens) (f : X ⟶ Y)
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    (liftHom U f hf).appTop (U.topIso.inv s) = f.appLE U ⊤ hf s :=
  ConcreteCategory.congr_hom (topIso_inv_liftHom_appTop U f hf) s

end Scheme.Opens

namespace IsAffineOpen

open Scheme

variable {U : Y.Opens}

/-- Two morphisms landing in an affine open are equal if they agree on its sections. -/
theorem appLE_hom_ext (hU : IsAffineOpen U) {f g : X ⟶ Y}
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U)
    (h : f.appLE U ⊤ hf = g.appLE U ⊤ hg) : f = g := by
  rw [← Scheme.Opens.liftHom_ι U _ hf, ← Scheme.Opens.liftHom_ι U _ hg]
  have : IsAffine U := hU
  congr 1
  apply ext_of_isAffine
  rwa [← cancel_epi U.topIso.inv, Scheme.Opens.topIso_inv_liftHom_appTop,
    Scheme.Opens.topIso_inv_liftHom_appTop]

/-- A ring map from the sections on an affine open to global sections is induced by a
morphism landing in that open. -/
theorem exists_appLE (hU : IsAffineOpen U) (φ : Γ(Y, U) ⟶ Γ(X, ⊤)) :
    ∃ f : X ⟶ Y, ∃ hf : ⊤ ≤ f ⁻¹ᵁ U, f.appLE U ⊤ hf = φ := by
  let g := X.toSpecΓ ≫ Spec.map φ ≫ hU.isoSpec.inv
  refine ⟨g ≫ U.ι, fun x _ ↦ (g x).2, ?_⟩
  rw [← Scheme.Hom.appLE_appTop _ _ _ U.ι_preimage_self.ge, ← Scheme.Opens.topIso_inv_eq_appLE U]
  dsimp only [g]
  rw [Hom.comp_appTop, Hom.comp_appTop, hU.isoSpec_inv_appTop, toSpecΓ_appTop]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ΓSpecIso_naturality]

end IsAffineOpen

end AbcDConjecture.AlgebraicGeometry
