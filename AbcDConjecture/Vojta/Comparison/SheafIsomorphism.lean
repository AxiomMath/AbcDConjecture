/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Data.Set.Image
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Topology.Sheaves.Stalks

/-!
# Transport along isomorphisms of sheaves of modules

An isomorphism induces linear equivalences on stalks and sections, preserving the
properties used to define ampleness and bigness.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopCat.Presheaf

namespace AbcDConjecture.Vojta.Comparison

variable {X : Scheme.{0}} {L L' M N : X.Modules}

/-- Being a line bundle is invariant under isomorphism. -/
public theorem isLine_iso (L M : X.Modules) (e : L ≅ M) (h : IsLine L) : IsLine M := by
  intro x
  obtain ⟨U, hx, ⟨t⟩⟩ := h x
  exact ⟨U, hx, ⟨(SheafOfModules.overFunctor X.ringCatSheaf U).mapIso e.symm ≪≫ t⟩⟩

/-- The module structure on a stalk of the sheaf used in `Generates`. -/
public scoped instance stalkModule (M : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (M.presheaf.stalk x : Type) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) (M := M.val) x

private def stalkAdd (e : M ≅ N) (x : X) :
    (M.presheaf.stalk x : Type) ≃+ (N.presheaf.stalk x : Type) :=
  ((Scheme.Modules.toPresheaf X ⋙ stalkFunctor _ x).mapIso e).addCommGroupIsoToAddEquiv

private theorem stalkAdd_germ (e : M ≅ N) {U : X.Opens} (x : X) (hx : x ∈ U) (s : Γ(M, U)) :
    stalkAdd e x (M.presheaf.germ U x hx s) = N.presheaf.germ U x hx (e.hom.app U s) :=
  stalkFunctor_map_germ_apply U x hx e.hom.mapPresheaf s

/-- The induced linear equivalence of stalks at `x`. -/
public def stalkEquiv (e : M ≅ N) (x : X) :
    (M.presheaf.stalk x : Type) ≃ₗ[X.presheaf.stalk x] (N.presheaf.stalk x : Type) where
  __ := stalkAdd e x
  map_smul' a v := by
    change stalkAdd e x (a • v) = a • stalkAdd e x v
    obtain ⟨U, hx, r, rfl⟩ := X.presheaf.exists_germ_eq a
    obtain ⟨V, h, hx', s, rfl⟩ := M.presheaf.exists_le_germ_eq v hx
    erw [← germ_res_apply _ (homOfLE h) x hx' r,
      ← PresheafOfModules.germ_smul (R := X.presheaf) (M := M.val), stalkAdd_germ,
      Scheme.Modules.Hom.app_smul, PresheafOfModules.germ_smul (R := X.presheaf) (M := N.val),
      stalkAdd_germ]
    rfl

/-- Transporting a germ agrees with taking the germ of the transported section. -/
public theorem stalkEquiv_germ (e : M ≅ N) {U : X.Opens} (x : X) (hx : x ∈ U) (s : Γ(M, U)) :
    stalkEquiv e x (M.presheaf.germ U x hx s) = N.presheaf.germ U x hx (e.hom.app U s) :=
  stalkAdd_germ e x hx s

/-- A section generates a stalk exactly when its image under the isomorphism does. -/
public theorem generates_iso (e : M ≅ N) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    Generates M s x hx ↔ Generates N (e.hom.app U s) x hx := by
  rw [Generates, Generates, ← Submodule.map_eq_top_iff (e := stalkEquiv e x),
    Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, stalkEquiv_germ]

open MonoidalCategory in
/-- Tensor products respect isomorphisms in both arguments. -/
public def tensorCongr (e : L ≅ L') (f : M ≅ N) : tensor L M ≅ tensor L' N := by
  let F : X.Modules ⥤ PresheafOfModulesOfCommRing X.presheaf := Scheme.Modules.toPresheafOfModules X
  exact (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso (F.mapIso e ⊗ᵢ F.mapIso f)

/-- Tensor powers respect isomorphisms of sheaves of modules. -/
public def tensorPowCongr (e : M ≅ N) (n : ℕ) : tensorPow M n ≅ tensorPow N n := by
  unfold tensorPow
  induction n with
  | zero => exact Iso.refl _
  | succ n ih =>
    erw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact tensorCongr ih e

/-- Isomorphic sheaves of modules have the same dimension of global sections. -/
public theorem dimensionOfSections_iso {k : Type} [Field k] (π : X ⟶ Spec (.of k))
    (e : M ≅ N) : dimensionOfSections π M = dimensionOfSections π N := by
  let F : X.Modules ⥤ ModuleCat Γ(X, ⊤) :=
    Scheme.Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation _ (op ⊤)
  let G := F ⋙ ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
  exact (G.mapIso e).toLinearEquiv.finrank_eq

/-- Ampleness is invariant under isomorphism. -/
public theorem ample_iso (e : M ≅ N) : Ample M ↔ Ample N := by
  have transport {A B : X.Modules} (i : A ≅ B) (h : Ample A) : Ample B := by
    intro x
    obtain ⟨n, hn, s, U, hx, hU⟩ := h x
    let j := tensorPowCongr i n
    exact ⟨n, hn, j.hom.app ⊤ s, U, hx,
      fun y => (hU y).trans (generates_iso j s y trivial)⟩
  exact ⟨transport e, transport e.symm⟩

/-- Bigness is invariant under isomorphism. -/
public theorem big_iso {k : Type} [Field k] (π : X ⟶ Spec (.of k))
    (e : M ≅ N) : Big π M ↔ Big π N := by
  have h (n : ℕ) : dimensionOfSections π (tensorPow M n) =
      dimensionOfSections π (tensorPow N n) := dimensionOfSections_iso π (tensorPowCongr e n)
  simp only [Big, h]

end AbcDConjecture.Vojta.Comparison
