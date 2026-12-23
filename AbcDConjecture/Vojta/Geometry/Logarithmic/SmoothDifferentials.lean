/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.ModSh.BC
public import AbcDConjecture.Transcendence.Geo.ModSh.Defs
public import AbcDConjecture.Transcendence.Geo.ModSh.Map
public import AbcDConjecture.Transcendence.Geo.ModSh.Pull
public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalComparison
public import AbcDConjecture.Vojta.Geometry.Logarithmic.Cotangent
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import AbcDConjecture.Transcendence.Geo.QC.BaseChange
import AbcDConjecture.Transcendence.Geo.QC.BaseChangeExact
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Transcendence.Geo.Smooth.Basic
import AbcDConjecture.Transcendence.Geo.Smooth.Criterion
import AbcDConjecture.Transcendence.Geo.Smooth.Rdim
import AbcDConjecture.Transcendence.Geo.TopSite.Reg
import AbcDConjecture.Vojta.Geometry.Logarithmic.JacobianScalar
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Prod

/-!
# Smooth differentials and canonical bundle comparison

The cotangent sequence for a composite of smooth morphisms is exact: bases
from smooth coordinate charts identify it, stalk by stalk, with a split
sequence. Taking determinants then compares the canonical lines.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory AbcDConjecture.Transcendence
open AbcDConjecture.AlgebraicGeometry.Scheme (𝒪)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom

namespace AbcDConjecture.Vojta.Geometry

open Module

private lemma exact_of_basis {R M N P ι κ : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    {u : M →ₗ[R] N} {v : N →ₗ[R] P}
    (a : Basis ι R M) (b : Basis κ R P) (c : Basis (ι ⊕ κ) R N)
    (hu : ∀ i, u (a i) = c (.inl i))
    (hz : ∀ i, v (c (.inl i)) = 0)
    (hv : ∀ j, v (c (.inr j)) = b j) :
    Function.Injective u ∧ Function.Exact u v ∧ Function.Surjective v := by
  let e := c.equiv (a.prod b) (Equiv.refl _)
  have h₁ : e.toLinearMap.comp u = LinearMap.inl R M P := a.ext fun i => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hu, Basis.equiv_apply, Basis.prod_apply]
    rfl
  have h₂ : v = (LinearMap.snd R M P).comp e.toLinearMap := c.ext fun i => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.equiv_apply, Basis.prod_apply]
    cases i with
    | inl i => exact hz _
    | inr j => exact hv _
  have hx (x : M) : e (u x) = (x, 0) := DFunLike.congr_fun h₁ x
  have hy (y : N) : v y = (e y).2 := DFunLike.congr_fun h₂ y
  refine ⟨fun x x' h => congrArg Prod.fst ((hx x).symm.trans
    ((congrArg e h).trans (hx x'))), fun y => ?_, fun z => ?_⟩
  · rw [hy]
    exact ⟨fun h => ⟨(e y).1, e.injective ((hx _).trans <| Prod.ext rfl h.symm)⟩, by
      rintro ⟨x, rfl⟩; rw [hx]⟩
  · exact ⟨e.symm (0, z), by rw [hy, e.apply_symm_apply]⟩

variable {X Y S T : Scheme.{0}}

/-- A semilinear module map over the identity scheme morphism is linear. -/
def _root_.AbcDConjecture.Transcendence.ModSh.Map.homId {M N : ModSh (𝒪 X)}
    (u : ModSh.Map (map𝒪 (𝟙 X)) M N) : M.Hom N where
  stalk x :=
    { toFun := u x
      map_add' := map_add _
      map_smul' := fun a b =>
        ((u x).map_smulₛₗ a b).trans
          (congrArg (· • u x b) (DFunLike.congr_fun (id_stalkMapAt x) a)) }
  good := Sheets.map_iff_regAt.mpr fun _ _ h => u.regAt h

namespace cotangent

variable (f : X ⟶ S) (g : S ⟶ T)

/-- Pull back differentials from the intermediate scheme into the tower. -/
def towerLeft : ((map𝒪 f).pullMod (cotangent g)).Hom (cotangent (f ≫ g)) :=
  ((map𝒪 f).isBC_unitMod (cotangent g)).lift (mapOver rfl)

/-- Pass from differentials over the bottom scheme to relative differentials over the middle. -/
def towerRight : (cotangent (f ≫ g)).Hom (cotangent f) :=
  (mapSquare (Category.id_comp (f ≫ g))).homId

lemma towerRight_dx (x : X) (a : X.presheaf.stalk x) :
    towerRight f g x (dx (f ≫ g) x a) = dx f x a :=
  (mapSquare_dx (Category.id_comp (f ≫ g)) x a).trans
    (congrArg (dx f x) (DFunLike.congr_fun (id_stalkMapAt x) a))

/-- The cotangent sequence of a smooth tower is short exact at every stalk. -/
lemma tower_exact [Smooth f] [Smooth g] (x : X) :
    Function.Injective (towerLeft f g x) ∧
    Function.Exact (towerLeft f g x) (towerRight f g x) ∧
    Function.Surjective (towerRight f g x) := by
  obtain ⟨z, h⟩ := (smoothAt f x).exists_chart
  obtain ⟨t, k⟩ := (smoothAt g (f x)).exists_chart
  have bc : IsBC (f.stalkMap x).hom (((map𝒪 f).unitMod (cotangent g)) x) :=
    (map𝒪 f).isBC_unitMod _ _
  refine exact_of_basis (R := X.presheaf.stalk x) (bc.basis (basis k)) (basis h)
    (basis (h.comp k)) (fun i => ?_) (fun i => ?_) (fun j => ?_)
  · rw [bc.basis_apply, basis_apply, basis_apply]
    exact (((map𝒪 f).isBC_unitMod (cotangent g)).lift_apply
      (mapOver (p := f) (f := g) rfl) x _).trans (mapOver_dx rfl _ _)
  · rw [basis_apply, towerRight_dx]
    exact dx_rel f x (t i)
  · rw [basis_apply, basis_apply, towerRight_dx]
    rfl

end cotangent

open cotangent

variable {f : X ⟶ S} [Smooth f]

/-- Formation of the relative canonical line commutes with base change. -/
lemma canonical_baseChange {p : Y ⟶ X} {q : T ⟶ S}
    {g : Y ⟶ T} (sq : IsPullback p g f q) (hf : ConstRdim f) :
    (canonical g).Isomorphic (lineMap p (canonical f)) :=
  have ⟨_, e⟩ := hf
  (isBC_mapSquare sq).detLine (vb e)

/-- Étale precomposition pulls back the relative canonical line. -/
lemma canonical_precomp (p : Y ⟶ X) [Etale p] (hf : ConstRdim f) :
    (canonical (p ≫ f)).Isomorphic (lineMap p (canonical f)) :=
  have ⟨_, e⟩ := hf
  (isBC_mapOver rfl).detLine (vb e)

/-- In a smooth tower, the canonical line is the product of the two relative factors. -/
lemma canonical_comp {g : S ⟶ T} [Smooth g] (hf : ConstRdim f) (hg : ConstRdim g) :
    (canonical (f ≫ g)).Isomorphic (canonical f * lineMap f (canonical g)) := by
  obtain ⟨m, e⟩ := hf
  obtain ⟨n, d⟩ := hg
  have t := tower_exact f g
  have e' (x : X) : rdim (f ≫ g) x = n + m := by rw [rdim_comp, e, d, add_comm]
  rw [mul_comm]
  exact (ModSh.detLine_exact _ _ (fun x => (t x).1) (fun x => (t x).2.1) (fun x => (t x).2.2)
    ((vb d).pull f) (vb e') (vb e) rfl).trans (((vb d).detLine_pull f).mul (.refl _))

/-- For an étale morphism the relative canonical line is trivial. -/
lemma canonical_etale (f : X ⟶ S) [Etale f] : (canonical f).Isomorphic 1 :=
  ModSh.detLine_zero_rank (vb (rdim_of_etale f))

end AbcDConjecture.Vojta.Geometry
