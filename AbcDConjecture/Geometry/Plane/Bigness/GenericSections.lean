/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.LogDet.SchemeData
public import AbcDConjecture.Vojta.Statements
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import AbcDConjecture.Geometry.LogDet.GenericSection
import AbcDConjecture.Geometry.LogDet.SectionFrames
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sober

/-!
# Gluing rational sections on an integral scheme

Sections of a locally rank-one module are determined by their generic germs, and a generic germ
that extends to every stalk extends globally.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopCat (Presheaf)
open scoped AbcDConjecture.LogDet

namespace AbcDConjecture.Plane

variable {X : Scheme.{0}} [IsIntegral X]

/-- The bundled specialization map underlying `LogDet.genericOfStalk`. -/
noncomputable abbrev toGeneric (L : X.Modules) (x : X) :
    L.presheaf.stalk x ⟶ L.presheaf.stalk (genericPoint X) :=
  AddCommGrpCat.ofHom <| (L.presheaf.stalkSpecializes (genericPoint_specializes x)).hom.copy
    (LogDet.genericOfStalk L x) rfl

@[simp] theorem toGeneric_genericPoint (L : X.Modules) : toGeneric L (genericPoint X) = 𝟙 _ :=
  Presheaf.stalkSpecializes_refl L.presheaf (genericPoint X)

/-- A local germ viewed in the generic stalk is the germ of that section at the generic point. -/
theorem toGeneric_germ (L : X.Modules) {U : X.Opens} {x : X} (hx : x ∈ U)
    (s : Γ(L, U)) :
    toGeneric L x (L.presheaf.germ U x hx s) =
      L.presheaf.germ U (genericPoint X)
        ((genericPoint_spec X).specializes (Set.mem_univ x) |>.mem_open U.isOpen hx) s :=
  LogDet.genericOfStalk_germ (L := L) x hx s

omit [IsIntegral X] in
private theorem module_germ_smul (L : X.Modules) {U : X.Opens} {x : X} (hx : x ∈ U)
    (a : Γ(X, U)) (s : Γ(L, U)) :
    L.presheaf.germ U x hx (a • s) = X.presheaf.germ U x hx a • L.presheaf.germ U x hx s :=
  PresheafOfModules.germ_smul L.val x U hx a s

/-- Passing to the generic stalk is semilinear over the map into the function field. -/
theorem toGeneric_smul (L : X.Modules) (x : X) (a : X.presheaf.stalk x)
    (s : L.presheaf.stalk x) :
    toGeneric L x (a • s) =
      algebraMap (X.presheaf.stalk x) X.functionField a • toGeneric L x s := by
  obtain ⟨U, hx, r, rfl⟩ := X.presheaf.exists_germ_eq a
  obtain ⟨V, hVU, hx', t, rfl⟩ := L.presheaf.exists_le_germ_eq s hx
  rw [← Presheaf.germ_res_apply _ (homOfLE hVU) x hx' r,
    ← module_germ_smul L hx', toGeneric_germ, toGeneric_germ]
  have : Nonempty V := ⟨⟨x, hx'⟩⟩
  rw [X.algebraMap_germ_eq_germToFunctionField hx', module_germ_smul]

/-- A local basis of a line bundle gives injectivity into its generic stalk. -/
theorem toGeneric_injective_of_rank_one (L : X.Modules) (hL : Vojta.IsLocallyFreeOfRank L 1)
    (x : X) : Function.Injective (toGeneric L x) := by
  obtain ⟨U, hx, s, hb⟩ := hL x
  obtain ⟨b, hbx⟩ := hb x hx
  have hη := ((genericPoint_spec X).specializes (Set.mem_univ x)).mem_open U.isOpen hx
  obtain ⟨c, hc⟩ := hb (genericPoint X) hη
  rw [injective_iff_map_eq_zero]
  intro t ht
  have he : t = b.repr t 0 • b 0 := by simpa using (b.sum_repr t).symm
  have hv : toGeneric L x (b 0) = c 0 := by rw [hbx, hc, toGeneric_germ]
  rw [he, toGeneric_smul, hv, smul_eq_zero] at ht
  have hr : b.repr t 0 = 0 := by
    rcases ht with h | h
    · exact (IsFractionRing.injective (X.presheaf.stalk x) X.functionField)
        (h.trans (map_zero (algebraMap _ _)).symm)
    · exact (c.ne_zero 0 h).elim
  rw [he, hr, zero_smul]

/-- A rational section that is the image of an element of every stalk is represented by a global
section, if the stalks inject into the generic stalk. -/
theorem exists_global_of_stalkwise (L : X.Modules)
    (hi : ∀ x : X, Function.Injective (toGeneric L x))
    {w : L.presheaf.stalk (genericPoint X)} (hw : ∀ x : X, w ∈ Set.range (toGeneric L x)) :
    ∃! s : Γ(L, ⊤), L.presheaf.germ ⊤ (genericPoint X) trivial s = w := by
  obtain ⟨s, hs, _⟩ := LogDet.globalOfStalk L hi w hw
  refine ⟨s, hs, fun t ht ↦ ?_⟩
  exact LogDet.injective_genericGerm L hi (U := ⊤) trivial (ht.trans hs.symm)

variable {k : Type} [Field k]

/-- Generic germ of a global section, viewed as a linear map over the base field. -/
noncomputable def genericSectionMap (π : X ⟶ Spec (.of k)) (L : X.Modules) :
    letI := Module.compHom Γ(L, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
    letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    letI := Module.compHom (L.presheaf.stalk (genericPoint X) : Type)
      ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom
    Γ(L, ⊤) →ₗ[k] (L.presheaf.stalk (genericPoint X) : Type) := by
  let α := (Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop
  letI := Module.compHom Γ(L, ⊤) α.hom
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  letI := Module.compHom (L.presheaf.stalk (genericPoint X) : Type)
    (α ≫ X.germToFunctionField ⊤).hom
  exact { (L.presheaf.germ ⊤ (genericPoint X) trivial).hom with
    map_smul' := fun a s ↦ module_germ_smul L (U := ⊤) trivial (α a) s }

theorem genericSectionMap_apply (π : X ⟶ Spec (.of k)) (L : X.Modules) (s : Γ(L, ⊤)) :
    genericSectionMap π L s = L.presheaf.germ ⊤ (genericPoint X) trivial s := by
  unfold genericSectionMap
  rfl

/-- Global sections of a line bundle on an integral scheme embed in the generic stalk. -/
theorem genericSectionMap_injective (π : X ⟶ Spec (.of k)) (L : X.Modules)
    (hL : Vojta.IsLocallyFreeOfRank L 1) : Function.Injective (genericSectionMap π L) :=
  LogDet.injective_genericGerm L (toGeneric_injective_of_rank_one L hL) (U := ⊤) trivial

/-- A linear family of generically independent rational sections that is regular in every stalk
lifts linearly and injectively into the global sections. -/
theorem exists_linearLift_of_stalkwise (π : X ⟶ Spec (.of k)) (L : X.Modules)
    (hL : Vojta.IsLocallyFreeOfRank L 1) {E : Type*} [AddCommGroup E] [Module k E] :
    letI := Module.compHom Γ(L, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
    letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    letI := Module.compHom (L.presheaf.stalk (genericPoint X) : Type)
      ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom
    ∀ (f : E →ₗ[k] (L.presheaf.stalk (genericPoint X) : Type)),
    Function.Injective f → (∀ e x, f e ∈ Set.range (toGeneric L x)) →
    ∃ i : E →ₗ[k] Γ(L, ⊤), Function.Injective i ∧ (genericSectionMap π L).comp i = f := by
  let := Module.compHom Γ(L, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
  let : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let := Module.compHom (L.presheaf.stalk (genericPoint X) : Type)
    ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom
  intro f hf hreg
  have hmem (e : E) : f e ∈ LinearMap.range (genericSectionMap π L) := by
    obtain ⟨s, hs, _⟩ :=
      exists_global_of_stalkwise L (toGeneric_injective_of_rank_one L hL) (hreg e)
    exact ⟨s, hs⟩
  let S := LinearEquiv.ofInjective (genericSectionMap π L) (genericSectionMap_injective π L hL)
  refine ⟨S.symm.toLinearMap.comp (f.codRestrict _ hmem), ?_, ?_⟩
  · exact S.symm.injective.comp (fun _ _ h ↦ hf (congrArg Subtype.val h))
  · ext e
    exact congrArg Subtype.val (S.apply_symm_apply (f.codRestrict _ hmem e))

end AbcDConjecture.Plane
