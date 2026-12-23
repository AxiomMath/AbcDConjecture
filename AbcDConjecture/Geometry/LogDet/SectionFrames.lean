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
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.Sheaves.Stalks

/-! # Local and generic coordinates of line-bundle sections -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace AbcDConjecture.LogDet

variable {V : Scheme.{0}} {L : V.Modules} {U : V.Opens}

private abbrev Trivialization (L : V.Modules) (U : V.Opens) :=
  SheafOfModules.unit (V.ringCatSheaf.over U) ≅ SheafOfModules.over L U

private def trivializationApp (τ : Trivialization L U) {W : V.Opens} (i : W ⟶ U) :
    Γ(V, W) ≃ₗ[Γ(V, W)] Γ(L, W) :=
  ((SheafOfModules.evaluation _ (op (Over.mk i))).mapIso τ).toLinearEquiv

private lemma trivializationApp_natural (τ : Trivialization L U)
    {W Z : V.Opens} (i : W ⟶ U) (j : Z ⟶ W) (r : Γ(V, W)) :
    L.presheaf.map j.op (trivializationApp τ i r) =
      trivializationApp τ (j ≫ i) (V.presheaf.map j.op r) := by
  let g : Over.mk (j ≫ i) ⟶ Over.mk i := Over.homMk j rfl
  exact (PresheafOfModules.naturality_apply τ.hom.val g.op r).symm

private abbrev trivializationSection (τ : Trivialization L U) : Γ(L, U) :=
  trivializationApp τ (𝟙 U) 1

private lemma germ_smul (p : V) (hp : p ∈ U) (r : Γ(V, U)) (v : Γ(L, U)) :
    L.presheaf.germ U p hp (r • v) = V.presheaf.germ U p hp r • L.presheaf.germ U p hp v :=
  PresheafOfModules.germ_smul L.val p U hp r v

private lemma trivializationApp_germ (τ : Trivialization L U) {W : V.Opens}
    (i : W ⟶ U) (p : V) (hp : p ∈ W) (r : Γ(V, W)) :
    L.presheaf.germ W p hp (trivializationApp τ i r) =
      V.presheaf.germ W p hp r • L.presheaf.germ U p (i.le hp) (trivializationSection τ) := by
  have h : L.presheaf.map i.op (trivializationSection τ) = trivializationApp τ i 1 := by
    simpa only [Category.comp_id, map_one] using
      trivializationApp_natural τ (𝟙 U) i 1
  have hr : trivializationApp τ i r = r • trivializationApp τ i 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hr, ← h, germ_smul, L.presheaf.germ_res_apply]

private def trivializationFrame (τ : Trivialization L U) (p : V) (hp : p ∈ U) :
    frameCoord L p := by
  let m := LinearMap.toSpanSingleton (V.presheaf.stalk p) (L.presheaf.stalk p : Type)
    (L.presheaf.germ U p hp (trivializationSection τ))
  refine (LinearEquiv.ofBijective m ⟨?_, ?_⟩).symm
  · intro a b hab
    obtain ⟨W, hWU, hpW, r, rfl⟩ := V.presheaf.exists_le_germ_eq a hp
    obtain ⟨Z, hZU, hpZ, s, rfl⟩ := V.presheaf.exists_le_germ_eq b hp
    change V.presheaf.germ W p hpW r • L.presheaf.germ U p hp (trivializationSection τ) =
      V.presheaf.germ Z p hpZ s • L.presheaf.germ U p hp (trivializationSection τ) at hab
    rw [← trivializationApp_germ τ (homOfLE hWU), ← trivializationApp_germ τ (homOfLE hZU)] at hab
    obtain ⟨T, hpT, i, j, hij⟩ := L.presheaf.germ_eq p hpW hpZ _ _ hab
    rw [trivializationApp_natural, trivializationApp_natural] at hij
    have h : i ≫ homOfLE hWU = j ≫ homOfLE hZU := Subsingleton.elim _ _
    rw [h] at hij
    exact V.presheaf.germ_ext T hpT i j ((trivializationApp τ _).injective hij)
  · intro v
    obtain ⟨W, hWU, hpW, s, rfl⟩ := L.presheaf.exists_le_germ_eq v hp
    let e := trivializationApp τ (homOfLE hWU)
    refine ⟨V.presheaf.germ W p hpW (e.symm s), ?_⟩
    change V.presheaf.germ W p hpW (e.symm s) •
      L.presheaf.germ U p hp (trivializationSection τ) = L.presheaf.germ W p hpW s
    rw [← trivializationApp_germ τ (homOfLE hWU)]
    exact congrArg (fun x : Γ(L, W) ↦ L.presheaf.germ W p hpW x) (e.apply_symm_apply s)

private lemma trivializationFrame_symm_one (τ : Trivialization L U) (p : V) (hp : p ∈ U) :
    (trivializationFrame τ p hp).symm 1 =
      L.presheaf.germ U p hp (trivializationSection τ) :=
  LinearMap.toSpanSingleton_apply_one _ _ _

/-- A line bundle admits a frame coordinate at every point. -/
theorem exists_frameCoord (hL : Vojta.IsLine L) (p : V) : Nonempty (frameCoord L p) := by
  obtain ⟨U, hp, ⟨τ⟩⟩ := hL p
  exact ⟨trivializationFrame τ.symm p hp⟩

private lemma eq_smul_frame {p : V} (e : frameCoord L p) (v : L.presheaf.stalk p) :
    v = e v • e.symm 1 := by
  apply e.injective
  rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]

/-- In any stalk frame, the coefficient of a section generating off `Δ` is represented by a
function whose germs are units off `Δ`. -/
theorem unitOff_frameCoord (hL : Vojta.IsLine L) {Δ : V.IdealSheafData} {s : Γ(L, ⊤)}
    (hs : ∀ y : V, y ∉ Δ.support → Vojta.Generates L s y trivial)
    (p : V) (e : frameCoord L p) : unitOff Δ p (e (L.presheaf.germ ⊤ p trivial s)) := by
  obtain ⟨W, hpW, t, ht⟩ := L.presheaf.exists_germ_eq (e.symm 1)
  obtain ⟨Z, hZW, hpZ, f, hf⟩ := V.presheaf.exists_le_germ_eq
    (e (L.presheaf.germ ⊤ p trivial s)) hpW
  let i : Z ⟶ W := homOfLE hZW
  have h : L.presheaf.germ ⊤ p trivial s =
      L.presheaf.germ Z p hpZ (f • L.presheaf.map i.op t) := by
    rw [germ_smul, L.presheaf.germ_res_apply, ht, hf]
    exact eq_smul_frame e _
  obtain ⟨T, hpT, j, l, hl⟩ := L.presheaf.germ_eq (U := ⊤) p trivial hpZ _ _ h
  refine ⟨T, hpT, V.presheaf.map l.op f, (V.presheaf.germ_res_apply l p hpT f).trans hf, ?_⟩
  intro y hy hyΔ
  obtain ⟨ey⟩ := exists_frameCoord hL y
  have hm : ey.symm 1 ∈ Submodule.span (V.presheaf.stalk y)
      {L.presheaf.germ ⊤ y trivial s} := by
    rw [show Submodule.span (V.presheaf.stalk y) {L.presheaf.germ ⊤ y trivial s} = ⊤ from
      hs y hyΔ]
    exact Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  have hsy : L.presheaf.germ ⊤ y trivial s =
      V.presheaf.germ T y hy (V.presheaf.map l.op f) •
        L.presheaf.germ T y hy (L.presheaf.map l.op (L.presheaf.map i.op t)) := by
    rw [← L.presheaf.germ_res_apply j y hy s, hl, L.map_smul, germ_smul]
  have he := congrArg ey ha
  rw [hsy, map_smul, map_smul, ey.apply_symm_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] at he
  exact isUnit_iff_dvd_one.mpr ⟨_, he.symm⟩

variable [IsIntegral V]

/--
Taking the generic specialization of a germ agrees with taking the germ at the generic point.
-/
theorem genericOfStalk_germ (p : V) (hp : p ∈ U) (s : Γ(L, U)) :
    genericOfStalk L p (L.presheaf.germ U p hp s) =
      L.presheaf.germ U (genericPoint V) ((genericPoint_specializes p).mem_open U.isOpen hp) s :=
  L.presheaf.germ_stalkSpecializes_apply hp (genericPoint_specializes p) s

/-- Specializing a global section's germ to the generic point gives its generic value. -/
@[simp] theorem genericOfStalk_global_germ (p : V) (s : Γ(L, ⊤)) :
    genericOfStalk L p (L.presheaf.germ ⊤ p trivial s) = genericValue L s :=
  genericOfStalk_germ (U := ⊤) p trivial s

private lemma genericOfStalk_smul (p : V) (r : V.presheaf.stalk p) (v : L.presheaf.stalk p) :
    genericOfStalk L p (r • v) =
      algebraMap (V.presheaf.stalk p) V.functionField r • genericOfStalk L p v := by
  obtain ⟨U, hp, f, rfl⟩ := V.presheaf.exists_germ_eq r
  obtain ⟨W, hWU, hpW, s, rfl⟩ := L.presheaf.exists_le_germ_eq v hp
  let i : W ⟶ U := homOfLE hWU
  rw [← V.presheaf.germ_res_apply i p hpW f, ← germ_smul,
    genericOfStalk_germ, genericOfStalk_germ, germ_smul]
  let : Nonempty W := ⟨⟨p, hpW⟩⟩
  rw [V.algebraMap_germ_eq_germToFunctionField hpW]

/-- Specialization to the generic fibre multiplies the generic frame by the image of the stalk
coordinate in the function field. -/
theorem generic_frame_smul (p : V) (e : frameCoord L p) (v : L.presheaf.stalk p) :
    genericOfStalk L p v =
      algebraMap (V.presheaf.stalk p) V.functionField (e v) • genericOfStalk L p (e.symm 1) :=
  (congrArg (genericOfStalk L p) (eq_smul_frame e v)).trans (genericOfStalk_smul p _ _)

/-- The germ of a line bundle at any point injects into its generic fibre. -/
theorem genericOfStalk_injective (hL : Vojta.IsLine L) (p : V) :
    Function.Injective (genericOfStalk L p) := by
  obtain ⟨U, hp, ⟨τ⟩⟩ := hL p
  let e := trivializationFrame τ.symm p hp
  let hη := (genericPoint_specializes p).mem_open U.isOpen hp
  let eη := trivializationFrame τ.symm (genericPoint V) hη
  have he : genericOfStalk L p (e.symm 1) = eη.symm 1 := by
    rw [trivializationFrame_symm_one, trivializationFrame_symm_one, genericOfStalk_germ]
  intro v w hvw
  rw [generic_frame_smul p e v, generic_frame_smul p e w, he] at hvw
  apply e.injective (IsFractionRing.injective (V.presheaf.stalk p) V.functionField ?_)
  simpa only [map_smul, eη.apply_symm_apply, smul_eq_mul, mul_one] using congrArg eη hvw

/-- A stalk frame has nonzero image in the generic fibre. -/
theorem generic_frame_ne_zero (hL : Vojta.IsLine L) (p : V) (e : frameCoord L p) :
    genericOfStalk L p (e.symm 1) ≠ 0 := by
  intro h
  have hz : genericOfStalk L p 0 = 0 := by
    exact map_zero (ConcreteCategory.hom (L.presheaf.stalkSpecializes (genericPoint_specializes p)))
  have h' := congrArg e (genericOfStalk_injective hL p (h.trans hz.symm))
  rw [e.apply_symm_apply, map_zero] at h'
  exact one_ne_zero h'

end AbcDConjecture.LogDet
