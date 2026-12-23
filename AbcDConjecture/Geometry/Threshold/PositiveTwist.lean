/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Transcendence.Geo.Ideal.FG
import AbcDConjecture.Transcendence.Geo.Ideal.Line
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Transcendence.Geo.TopSite.Reg
import AbcDConjecture.Transcendence.Geo.Topos.Basic
import AbcDConjecture.Transcendence.RingSh.SchemeModules
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Comparison.LineBundle
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Comparison.SheafIsomorphism
import AbcDConjecture.Vojta.Comparison.Volume
import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
import AbcDConjecture.Vojta.Geometry.Numerical.NumericalFacts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Module.RingHom
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Topology.Closure
import Mathlib.Topology.Sober

/-! # Passing from an effective difference to a big bundle and a slope -/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Threshold

open scoped NNReal nonZeroDivisors

private noncomputable def tensorUnitLeftIso {X : Scheme.{0}} (M : X.Modules) :
    Vojta.tensor (SheafOfModules.unit X.ringCatSheaf) M ≅ M := by
  let R := X.ringCatSheaf
  let F := PresheafOfModules.sheafification (𝟙 R.obj)
  let e : ((PresheafOfModules.restrictScalars (𝟙 R.obj)).obj M.val) ≅ M.val :=
    PresheafOfModules.isoMk (fun U => (ModuleCat.restrictScalarsId (R.obj.obj U)).app _) (by
      intro U V i
      ext v
      rfl)
  let P : PresheafOfModulesOfCommRing X.presheaf := M.val
  let u := MonoidalCategoryStruct.leftUnitor P
  let a := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let c := (asIso a.counit).app M
  exact F.mapIso u ≪≫ F.mapIso e.symm ≪≫ c

private theorem tensorPow_succ {X : Scheme.{0}} (A : X.Modules) (n : ℕ) :
    Vojta.tensorPow A (n + 1) = Vojta.tensor (Vojta.tensorPow A n) A :=
  Function.iterate_succ_apply' (fun M => Vojta.tensor M A) n _

private theorem numClass_tensorPow {X : Scheme.{0}}
    (hnum : ∀ L M : X.Modules, Vojta.IsLine L → Vojta.IsLine M →
      Vojta.numClass (Vojta.tensor L M) = Vojta.numClass L + Vojta.numClass M)
    (A : X.Modules) (hA : Vojta.IsLine A) (n : ℕ) :
    Vojta.numClass (Vojta.tensorPow A n) = (n : ℝ) • Vojta.numClass A := by
  induction n with
  | zero =>
    let U := SheafOfModules.unit X.ringCatSheaf
    have hu : Vojta.IsLine U := Vojta.Comparison.isLine_unit X
    have h := (hnum U A hu hA).symm.trans (Vojta.Comparison.numClass_iso (tensorUnitLeftIso A))
    rw [show Vojta.tensorPow A 0 = U from rfl, Nat.cast_zero, zero_smul]
    exact add_right_cancel (h.trans (zero_add _).symm)
  | succ n ih =>
    rw [tensorPow_succ, hnum _ _ (Vojta.Comparison.isLine_powers A hA n) hA, ih,
      Nat.cast_succ, add_smul, one_smul]

private theorem positiveSlope_of_cartier {X : Scheme.{0}}
    (hnum : ∀ L M : X.Modules, Vojta.IsLine L → Vojta.IsLine M →
      Vojta.numClass (Vojta.tensor L M) = Vojta.numClass L + Vojta.numClass M)
    {A L L' : X.Modules} (hA : Vojta.IsLine A)
    (hL : Vojta.IsLine L) (hL' : Vojta.IsLine L')
    (hinv : Vojta.tensor L L' ≅ SheafOfModules.unit X.ringCatSheaf)
    {T : ℕ} (hT : 0 < T) {D : X.IdealSheafData} (hD : Vojta.IsEffectiveCartier D)
    (hline : Vojta.LineOf D (Vojta.tensor (Vojta.tensorPow A T) L')) :
    1 / (T : ℝ) ∈ Vojta.slopes A L := by
  let M := Vojta.tensor (Vojta.tensorPow A T) L'
  let C : Submodule ℝ≥0 (Vojta.Curve X → ℝ) := Submodule.span ℝ≥0
    (Vojta.numClass '' {N : X.Modules | ∃ E, Vojta.IsEffectiveCartier E ∧ Vojta.LineOf E N})
  have hm : Vojta.numClass M ∈ C := Submodule.subset_span ⟨M, ⟨D, hD, hline⟩, rfl⟩
  have hz : Vojta.numClass (SheafOfModules.unit X.ringCatSheaf) = 0 := by
    simpa only [show Vojta.tensorPow A 0 = SheafOfModules.unit X.ringCatSheaf from rfl,
      Nat.cast_zero, zero_smul] using numClass_tensorPow hnum A hA 0
  have hinv' : Vojta.numClass L' = -Vojta.numClass L := by
    apply eq_neg_of_add_eq_zero_right
    rw [← hnum L L' hL hL', Vojta.Comparison.numClass_iso hinv, hz]
  have hclass : Vojta.numClass M = (T : ℝ) • Vojta.numClass A - Vojta.numClass L := by
    rw [show M = Vojta.tensor (Vojta.tensorPow A T) L' from rfl,
      hnum _ _ (Vojta.Comparison.isLine_powers A hA T) hL', numClass_tensorPow hnum A hA,
      hinv', sub_eq_add_neg]
  let t : ℝ≥0 := ⟨1 / (T : ℝ), by positivity⟩
  have hscale : (t : ℝ) * (T : ℝ) = 1 := by
    exact div_mul_cancel₀ 1 (by exact_mod_cast hT.ne')
  have heq : t • Vojta.numClass M = Vojta.numClass A - (1 / (T : ℝ)) • Vojta.numClass L := by
    change (t : ℝ) • Vojta.numClass M = _
    rw [hclass, smul_sub, smul_smul, hscale, one_smul]
    rfl
  refine ⟨t.property, subset_closure ?_⟩
  rw [← heq]
  exact C.smul_mem t hm

private theorem big_of_sectionGrowth {k : Type} [Field k] {X : Scheme.{0}}
    (π : X ⟶ Spec (.of k)) {A L : X.Modules} (hbig : Vojta.Big π L)
    {T : ℕ} (hT : 0 < T)
    (hcompare : ∀ m, Vojta.dimensionOfSections π (Vojta.tensorPow L m) ≤
      Vojta.dimensionOfSections π (Vojta.tensorPow A (T * m))) : Vojta.Big π A := by
  obtain ⟨d, hd, C, hg⟩ := hbig
  refine ⟨d, hd, T ^ d * C, Filter.frequently_atTop.mpr fun n => ?_⟩
  obtain ⟨m, hnm, hm⟩ := hg.forall_exists_of_atTop n
  refine ⟨T * m, hnm.trans ?_, ?_⟩
  · simpa using Nat.mul_le_mul_right m (show 1 ≤ T from hT)
  · rw [mul_pow, mul_assoc]
    exact Nat.mul_le_mul_left _ (hm.trans (Nat.mul_le_mul_left _ (hcompare m)))

section FramedLines

open AbcDConjecture.Transcendence AbcDConjecture.Transcendence.LineBundle
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw modSec modSec_smul secEquiv)
open Vojta.Comparison
open Vojta.Geometry.Bridge (sheaf)

private theorem raw_ne_zero_at {X : Scheme.{0}} [IsIntegral X] {B : Line X} {s : Raw X}
    (hs : B.Reg s) (hne : s ≠ 0) (x : X) : s x ≠ 0 := by
  have hgen (y : X) : s y = 0 ↔ s (genericPoint X) = 0 := by
    obtain ⟨u, hu⟩ := B.exists_frame' y
    obtain ⟨U, hyU, a, ha⟩ := hu.frame_iff'.mp (hs y)
    have hηU : genericPoint X ∈ U :=
      ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨y, Set.mem_univ y, hyU⟩
    have hcoord (z : X) (hz : z ∈ U) : a = 0 ↔ s z = 0 := by
      have he : ((u⁻¹ : (Raw X)ˣ).val z) * s z = X.presheaf.germ U z hz a := ha z hz
      have hz' := (Pi.isUnit_iff.mp (u⁻¹).isUnit z).ne_zero
      rw [← (germ_injective_of_isIntegral X z hz).eq_iff,
        (X.presheaf.germ U z hz).hom.map_zero, ← he, mul_eq_zero]
      exact or_iff_right hz'
    exact (hcoord y hyU).symm.trans (hcoord _ hηU)
  intro hx
  apply hne
  funext y
  exact (hgen y).mpr ((hgen x).mp hx)

private noncomputable def mulFramedSection {X : Scheme.{0}} {K B : Line X} {s : Raw X}
    (hs : B.Reg s) : Γ(sheaf K, ⊤) →ₗ[Γ(X, ⊤)] Γ(sheaf (K * B), ⊤) := by
  let secK := modSec X K.toMod ⊤
  let secKB := modSec X (K * B).toMod ⊤
  let mulSection (v : K.toMod.Sec ⊤) : (K * B).toMod.Sec ⊤ := by
    let w : Raw X := fun x => v x ⟨trivial⟩
    have hw : K.toMod.sheets.Good (U := (⊤ : X.Opens)) (fun x _ => w x) := v.good
    have hv : K.Reg w := fun _ => hw.regOn trivial
    exact Sheets.mkSec _ (fun x _ => (w * s) x)
      (Sheets.regOn_iff_good.mp ((hv.mul hs).regOn _))
  refine { toFun := fun v => secKB.symm (mulSection (secK v)), map_add' := ?_, map_smul' := ?_ }
  · intro a b
    apply secKB.injective
    simp only [map_add, AddEquiv.apply_symm_apply]
    apply Sheets.Hom.ext
    funext x hx
    let a' : Raw X := fun x => secK a x ⟨trivial⟩
    let b' : Raw X := fun x => secK b x ⟨trivial⟩
    change (a' x + b' x) * s x = a' x * s x + b' x * s x
    exact add_mul _ _ _
  · intro r a
    apply secKB.injective
    change secKB (secKB.symm (mulSection (secK (r • a)))) =
      secKB (r • secKB.symm (mulSection (secK a)))
    have hsK : secK (r • a) = _ := modSec_smul X K.toMod ⊤ r a
    have hsKB (v) : secKB (r • v) = _ := modSec_smul X (K * B).toMod ⊤ r v
    rw [hsKB, secKB.apply_symm_apply, secKB.apply_symm_apply, hsK]
    apply Sheets.Hom.ext
    funext x hx
    let r' : Raw X := fun x => secEquiv X ⊤ r x ⟨trivial⟩
    let a' : Raw X := fun x => secK a x ⟨trivial⟩
    change (r' x * a' x) * s x = r' x * (a' x * s x)
    exact mul_assoc _ _ _

private theorem dimSections_le_mulFramed {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (.of k)) {K B : Line X} {s : Raw X} (hs : B.Reg s) (hne : s ≠ 0)
    (hf : letI := Module.compHom Γ(sheaf (K * B), ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
      Module.Finite k Γ(sheaf (K * B), ⊤)) :
    Vojta.dimensionOfSections π (sheaf K) ≤ Vojta.dimensionOfSections π (sheaf (K * B)) := by
  let σ := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
  let := Module.compHom Γ(sheaf K, ⊤) σ
  let := Module.compHom Γ(sheaf (K * B), ⊤) σ
  let : Module.Finite k Γ(sheaf (K * B), ⊤) := hf
  let g := mulFramedSection (K := K) hs
  let f : Γ(sheaf K, ⊤) →ₗ[k] Γ(sheaf (K * B), ⊤) :=
    { toFun := g, map_add' := map_add g, map_smul' := fun r v => g.map_smul (σ r) v }
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro a b he
  apply (modSec X K.toMod ⊤).injective
  apply Sheets.Hom.ext
  funext x hx
  apply mul_right_cancel₀ (raw_ne_zero_at hs hne x)
  have h := congrArg (fun z => modSec X (K * B).toMod ⊤ z x hx) he
  change modSec X (K * B).toMod ⊤ ((mulFramedSection hs) a) x hx =
    modSec X (K * B).toMod ⊤ ((mulFramedSection hs) b) x hx at h
  simpa only [mulFramedSection, LinearMap.coe_mk, AddHom.coe_mk,
    AddEquiv.apply_symm_apply, Sheets.mkSec_app, Pi.mul_apply] using h

private theorem cartier_of_section {X : Scheme.{0}} [IsIntegral X]
    {M : X.Modules} (hM : Vojta.IsLine M) (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    ∃ D : X.IdealSheafData, Vojta.IsEffectiveCartier D ∧ Vojta.LineOf D M := by
  obtain ⟨B, ⟨e⟩⟩ := isLine_iff_exists_representation.mp hM
  have hr := raw_reg e s
  have hne := (raw_ne_zero e s).mpr hs
  have hregular (x : X) : raw e s x ∈ (X.presheaf.stalk x)⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (raw_ne_zero_at hr hne x)
  obtain ⟨D, he⟩ := AlgebraicGeometry.Scheme.IdealSheafData.exists_ideal_line hr
  have hD : Vojta.IsEffectiveCartier D := AlgebraicGeometry.Scheme.IdealSheafData.isCartier_iff.mp
    (AlgebraicGeometry.Scheme.IdealSheafData.isCartier_line hr hregular he)
  refine ⟨D, hD, hM, s, fun x => ⟨coord e x, ?_⟩⟩
  change Vojta.idealAt D x = Ideal.span {coord e x (M.presheaf.germ ⊤ x trivial s)} ∧
    coord e x (M.presheaf.germ ⊤ x trivial s) ∈ _
  rw [raw_coord e (U := ⊤) s x trivial]
  exact ⟨he x, hregular x⟩

private theorem big_of_section_via_frames {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (.of k))
    (hfin : ∀ M : X.Modules, Vojta.IsLine M →
      letI := Module.compHom Γ(M, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
      Module.Finite k Γ(M, ⊤))
    {A L L' : X.Modules} (hA : Vojta.IsLine A) (hL : Vojta.IsLine L) (hL' : Vojta.IsLine L')
    (hbig : Vojta.Big π L) (hinv : Vojta.tensor L L' ≅ SheafOfModules.unit X.ringCatSheaf)
    {T : ℕ} (hT : 0 < T) {s : Γ(Vojta.tensor (Vojta.tensorPow A T) L', ⊤)} (hs : s ≠ 0) :
    Vojta.Big π A := by
  obtain ⟨a, ea⟩ := isLine_iff_exists_representation.mp hA
  obtain ⟨l, el⟩ := isLine_iff_exists_representation.mp hL
  obtain ⟨l', el'⟩ := isLine_iff_exists_representation.mp hL'
  let B := a ^ T * l'
  obtain ⟨e⟩ := (ea.pow T).mul el'
  have hr := raw_reg e s
  have hr0 := (raw_ne_zero e s).mpr hs
  have hll : (l * l').Isomorphic 1 := ((el.mul el').trans hinv).isomorphic (represents_unit X)
  have hcancel : (l * B).Isomorphic (a ^ T) := by
    dsimp only [B]
    rw [mul_left_comm]
    simpa only [mul_one] using (LineBundle.Isomorphic.refl (a ^ T)).mul hll
  apply big_of_sectionGrowth π hbig hT
  intro m
  obtain ⟨em⟩ := el.pow m
  have hiso : (a ^ (T * m)).Isomorphic (l ^ m * B ^ m) := by
    rw [← mul_pow, pow_mul]
    exact (hcancel.pow m).symm
  obtain ⟨eTm⟩ := (ea.pow (T * m)).congr hiso
  rw [dimensionOfSections_iso π em, dimensionOfSections_iso π eTm]
  exact dimSections_le_mulFramed π (hr.pow m) (pow_ne_zero _ hr0)
    (hfin _ (represents_sheaf _).line)

end FramedLines

/-- Effectivity of `T A - L` for `L` big gives bigness of `A` and an actual slope. -/
public theorem positive_twist {k : Type} [Field k]
    [IsAlgClosed k] [CharZero k] {V : Scheme.{0}} [IsIntegral V] (π : V ⟶ Spec (.of k))
    (hp : Vojta.Projective π) (A L L' : V.Modules) (hA : Vojta.IsLine A) (hL : Vojta.IsLine L)
    (hL' : Vojta.IsLine L') (hbig : Vojta.Big π L)
    (hinv : Nonempty (Vojta.tensor L L' ≅ SheafOfModules.unit V.ringCatSheaf))
    (T : ℕ) (hT : 0 < T) (s : Γ(Vojta.tensor (Vojta.tensorPow A T) L', ⊤)) (hs : s ≠ 0) :
    Vojta.Big π A ∧ 1 / (T : ℝ) ∈ Vojta.slopes A L := by
  let := (Vojta.Comparison.projective_iff π).mp hp
  let := AbcDConjecture.AlgebraicGeometry.IsProjective.isProper (f := π)
  obtain ⟨e⟩ := hinv
  obtain ⟨D, hD, hline⟩ := cartier_of_section
    (Vojta.Comparison.isLine_tensor _ _ (Vojta.Comparison.isLine_powers A hA T) hL') s hs
  exact ⟨big_of_section_via_frames π (Vojta.Comparison.variety π).finite hA hL hL' hbig e hT hs,
    positiveSlope_of_cartier (Vojta.Geometry.numericalFacts π).num hA hL hL' e hT hD hline⟩

end AbcDConjecture.Threshold
