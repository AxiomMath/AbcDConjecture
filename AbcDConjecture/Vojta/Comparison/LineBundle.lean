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
public import AbcDConjecture.Vojta.Comparison.SheafIsomorphism
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.PushforwardZeroMonoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Modules.Presheaf
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import Mathlib.Geometry.RingedSpace.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.Defs
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.CommRingCat
import Mathlib.Topology.Sheaves.Stalks

/-! # Local trivializations of line bundles and stalk ideals -/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped nonZeroDivisors

namespace AbcDConjecture.Vojta.Comparison

variable {X Y : Scheme.{0}}

/-- The structure sheaf is a line bundle. -/
public theorem isLine_unit (X : Scheme.{0}) : IsLine (.unit X.ringCatSheaf) := by
  intro x
  exact ⟨⊤, trivial, ⟨SheafOfModules.overMapUnitIso (homOfLE le_rfl : (⊤ : X.Opens) ⟶ ⊤)⟩⟩

open Scheme.Modules in
/-- A pullback of a line bundle is a line bundle. -/
public theorem isLine_pull {Y : Scheme.{0}} (f : Y ⟶ X) (L : X.Modules) (h : IsLine L) :
    IsLine ((pullback f).obj L) := by
  intro y
  obtain ⟨U, hy, ⟨t⟩⟩ := h (f y)
  let V := f ⁻¹ᵁ U
  let E := (overEquiv U).functor
  let tU : restrict L U.ι ≅ .unit U.toScheme.ringCatSheaf :=
    ((overFunctorEquiv U).app L).symm ≪≫ E.mapIso t ≪≫
      (E.mapIso (SheafOfModules.overMapUnitIso (homOfLE le_rfl : U ⟶ U))).symm ≪≫
      (overFunctorEquiv U).app (.unit X.ringCatSheaf) ≪≫ restrictUnitIso U.ι
  let g := f ∣_ U
  let ef : restrict ((pullback f).obj L) V.ι ≅ (pullback g).obj (restrict L U.ι) :=
    (restrictFunctorIsoPullback V.ι).app _ ≪≫ (pullbackComp V.ι f).app L ≪≫
      (pullbackCongr (morphismRestrict_ι f U).symm).app L ≪≫ (pullbackComp g U.ι).symm.app L ≪≫
      (pullback g).mapIso ((restrictFunctorIsoPullback U.ι).app L).symm
  have : (SheafOfModules.pushforward g.toRingCatSheafHom).IsRightAdjoint :=
    show (pushforward g).IsRightAdjoint from inferInstance
  have : Limits.PreservesLimit (Functor.empty.{0} U.toScheme.Opens) (Opens.map g.base) :=
    Limits.preservesTerminal_of_iso (Opens.map g.base)
      ((Opens.map g.base).mapIso (Limits.terminalIsoIsTerminal Limits.isTerminalTop) ≪≫
        eqToIso (Opens.map_top g.base) ≪≫ (Limits.terminalIsoIsTerminal Limits.isTerminalTop).symm)
  have : (Opens.map g.base).Final := inferInstance
  have hg : IsIso (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) :=
    SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal (F := Opens.map g.base) g.toRingCatSheafHom
  let eG : (pullback g).obj (.unit U.toScheme.ringCatSheaf) ≅ .unit V.toScheme.ringCatSheaf :=
    @asIso _ _ _ _ (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) hg
  let uV := (overFunctorEquiv V).app (.unit Y.ringCatSheaf) ≪≫ restrictUnitIso V.ι
  have eV := (overFunctorEquiv V).app ((pullback f).obj L) ≪≫ ef ≪≫
    (pullback g).mapIso tU ≪≫ eG ≪≫ uV.symm ≪≫
    (overEquiv V).functor.mapIso (SheafOfModules.overMapUnitIso (homOfLE le_rfl : V ⟶ V))
  exact ⟨V, hy, ⟨(overEquiv V).fullyFaithfulFunctor.preimageIso eV⟩⟩

private noncomputable def restrictTrivialization {L : X.Modules} {U V : X.Opens} (h : V ≤ U)
    (e : L.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) :
    L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V) :=
  ((SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).app L).symm ≪≫
    (SheafOfModules.overMap X.ringCatSheaf (homOfLE h)).mapIso e ≪≫
    SheafOfModules.overMapUnitIso (homOfLE h)

open MonoidalCategory in
private theorem tensorOverTrivial {L M : X.Modules} {W : X.Opens}
    (eL : L.over W ≅ SheafOfModules.unit (X.ringCatSheaf.over W))
    (eM : M.over W ≅ SheafOfModules.unit (X.ringCatSheaf.over W)) :
    Nonempty ((tensor L M).over W ≅ SheafOfModules.unit (X.ringCatSheaf.over W)) := by
  let J := Opens.grothendieckTopology X
  let R : Sheaf J RingCat := X.ringCatSheaf
  let Q := R.over W
  let C := Over.forget W
  let P := PresheafOfModules.pushforward₀OfCommRingCat C X.presheaf
  let N : PresheafOfModulesOfCommRing (C.op ⋙ X.presheaf) := (SheafOfModules.unit Q).val
  let eL' : P.obj L.val ≅ N := (SheafOfModules.forget Q).mapIso eL
  let eM' : P.obj M.val ≅ N := (SheafOfModules.forget Q).mapIso eM
  let S := PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.presheaf) L.val M.val
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app S
  let u : N ≅ P.obj S :=
    (leftUnitor N).symm ≪≫
      (eL'.symm ⊗ᵢ eM'.symm) ≪≫ Functor.Monoidal.μIso P L.val M.val
  let h : SheafOfModules.unit Q ⟶ (tensor L M).over W := ⟨u.hom ≫ P.map η⟩
  let toAb := PresheafOfModules.toPresheaf ((C.op ⋙ X.presheaf) ⋙ forget₂ CommRingCat RingCat)
  have hη : J.W ((PresheafOfModules.toPresheaf R.obj).map η) :=
    (PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app (𝟙 R.obj) S).symm ▸
      J.W_toSheafify S.presheaf
  have : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R.obj).map η) :=
    hη.isLocallyInjective
  have : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R.obj).map η) :=
    hη.isLocallySurjective
  have : Presheaf.IsLocallyInjective (J.over W) (toAb.map (P.map η)) :=
    Presheaf.isLocallyInjective_whisker (J.over W) J C ((PresheafOfModules.toPresheaf R.obj).map η)
  have : Presheaf.IsLocallySurjective (J.over W) (toAb.map (P.map η)) :=
    Presheaf.isLocallySurjective_whisker (J.over W) J C ((PresheafOfModules.toPresheaf R.obj).map η)
  have : IsIso (toAb.map u.hom) := Functor.map_isIso toAb u.hom
  have : Presheaf.IsLocallyInjective (J.over W) (toAb.map u.hom) := inferInstance
  have : Presheaf.IsLocallySurjective (J.over W) (toAb.map u.hom) := inferInstance
  have hinj : Sheaf.IsLocallyInjective ((SheafOfModules.toSheaf Q).map h) := by
    change Presheaf.IsLocallyInjective (J.over W) (toAb.map (u.hom ≫ P.map η))
    rw [toAb.map_comp]
    infer_instance
  have hsurj : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf Q).map h) := by
    change Presheaf.IsLocallySurjective (J.over W) (toAb.map (u.hom ≫ P.map η))
    rw [toAb.map_comp]
    infer_instance
  have : IsIso ((SheafOfModules.toSheaf Q).map h) :=
    (Sheaf.isLocallyBijective_iff_isIso _).mp ⟨hinj, hsurj⟩
  have : IsIso h := isIso_of_reflects_iso h (SheafOfModules.toSheaf Q)
  exact ⟨(asIso h).symm⟩

/-- The tensor product of two line bundles is a line bundle. -/
public theorem isLine_tensor (L M : X.Modules) (hL : IsLine L) (hM : IsLine M) :
    IsLine (tensor L M) := by
  intro x
  obtain ⟨U, hxU, ⟨eL⟩⟩ := hL x
  obtain ⟨V, hxV, ⟨eM⟩⟩ := hM x
  exact ⟨U ⊓ V, ⟨hxU, hxV⟩, tensorOverTrivial (restrictTrivialization inf_le_left eL)
    (restrictTrivialization inf_le_right eM)⟩

/-- Every tensor power of a line bundle is a line bundle. -/
public theorem isLine_powers (L : X.Modules) (h : IsLine L) (n : ℕ) :
    IsLine (tensorPow L n) := by
  induction n with
  | zero => exact isLine_unit X
  | succ n ih =>
    have hn : tensorPow L (n + 1) = tensor (tensorPow L n) L :=
      Function.iterate_succ_apply' (fun M => tensor M L) n _
    exact hn.symm ▸ isLine_tensor (tensorPow L n) L ih h

noncomputable local instance (L : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (L.presheaf.stalk x : Type) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) (M := L.val) x

open TopCat.Presheaf in
private theorem frameOfTrivialization (L : X.Modules) (U : X.Opens)
    (e : SheafOfModules.over L U ≅ SheafOfModules.unit _) :
    ∃ s : Γ(L, U), ∀ y (hy : y ∈ U),
      Function.Bijective (LinearMap.toSpanSingleton (X.presheaf.stalk y)
        (L.presheaf.stalk y : Type) (L.presheaf.germ U y hy s)) := by
  let s : Γ(L, U) := e.inv.val.app (op (Over.mk (𝟙 U))) (1 : Γ(X, U))
  refine ⟨s, fun y hy => ?_⟩
  let F (V : X.Opens) (hV : V ≤ U) : Γ(X, V) → Γ(L, V) :=
    e.inv.val.app (op (Over.mk (homOfLE hV)))
  have hF (V : X.Opens) (hV : V ≤ U) : Function.Bijective (F V hV) := by
    have : IsIso (e.inv.val.app (op (Over.mk (homOfLE hV)))) := by
      change IsIso (((SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ _).map e.inv))
      infer_instance
    exact ConcreteCategory.bijective_of_isIso (e.inv.val.app (op (Over.mk (homOfLE hV))))
  have hsmul (V : X.Opens) (hV : V ≤ U) (a : Γ(X, V)) :
      F V hV a = a • L.presheaf.map (homOfLE hV).op s := by
    let i : Over.mk (homOfLE hV) ⟶ Over.mk (𝟙 U) := Over.homMk (homOfLE hV)
    have hn := PresheafOfModules.naturality_apply e.inv.val i.op (1 : Γ(X, U))
    change F V hV (X.presheaf.map (homOfLE hV).op 1) = L.presheaf.map (homOfLE hV).op s at hn
    rw [map_one] at hn
    rw [← hn]
    have hm := (e.inv.val.app (op (Over.mk (homOfLE hV)))).hom.map_smul a (1 : Γ(X, V))
    change F V hV (a * 1) = a • F V hV 1 at hm
    simpa only [mul_one] using hm
  have hg (V : X.Opens) (hV : V ≤ U) (hyV : y ∈ V) (a : Γ(X, V)) :
      L.presheaf.germ V y hyV (F V hV a) =
        X.presheaf.germ V y hyV a • L.presheaf.germ U y hy s := by
    rw [hsmul]
    calc
      _ = X.presheaf.germ V y hyV a •
          L.presheaf.germ V y hyV (L.presheaf.map (homOfLE hV).op s) :=
        PresheafOfModules.germ_smul (R := X.presheaf) (M := L.val) y V hyV a _
      _ = _ := by rw [germ_res_apply]
  constructor
  · intro a b hab
    obtain ⟨V, hV, hyV, a', rfl⟩ := X.presheaf.exists_le_germ_eq a hy
    obtain ⟨W, hW, hyW, b', rfl⟩ := X.presheaf.exists_le_germ_eq b hyV
    rw [← germ_res_apply _ (homOfLE hW) y hyW a'] at hab ⊢
    rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply,
      ← hg W (hW.trans hV), ← hg W (hW.trans hV)] at hab
    obtain ⟨Z, hyZ, i, j, heq⟩ := L.presheaf.germ_eq y hyW hyW _ _ hab
    have hZX := i.le.trans (hW.trans hV)
    have hn (r : Γ(X, W)) :
        L.presheaf.map i.op (F W (hW.trans hV) r) = F Z hZX (X.presheaf.map i.op r) := by
      let k : Over.mk (homOfLE hZX) ⟶ Over.mk (homOfLE (hW.trans hV)) := Over.homMk i
      exact (PresheafOfModules.naturality_apply e.inv.val k.op r).symm
    have hij : j = i := Subsingleton.elim _ _
    rw [hij, hn, hn] at heq
    exact X.presheaf.germ_ext Z hyZ i i ((hF Z hZX).1 heq)
  · intro b
    obtain ⟨V, hV, hyV, b', rfl⟩ := L.presheaf.exists_le_germ_eq b hy
    obtain ⟨a, rfl⟩ := (hF V hV).2 b'
    exact ⟨X.presheaf.germ V y hyV a, (hg V hV hyV a).symm⟩

/-- A line bundle has linear coordinates in each stalk. -/
public theorem isLine_coords (L : X.Modules) (h : IsLine L) : Nonempty (StalkCoordinates L) := by
  classical
  have f (x : X) :
      Nonempty ((L.presheaf.stalk x : Type) ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x) := by
    obtain ⟨U, hx, ⟨e⟩⟩ := h x
    obtain ⟨s, hs⟩ := frameOfTrivialization L U e
    exact ⟨(LinearEquiv.ofBijective _ (hs x hx)).symm⟩
  exact ⟨fun x => Classical.choice (f x)⟩

/-- A line bundle admits a section that generates all stalks on a neighborhood of a point. -/
public theorem isLine_frame (L : X.Modules) (h : IsLine L) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (s : Γ(L, U)), ∀ y hy, Generates L s y hy := by
  obtain ⟨U, hx, ⟨e⟩⟩ := h x
  obtain ⟨s, hs⟩ := frameOfTrivialization L U e
  refine ⟨U, hx, s, fun y hy => ?_⟩
  unfold Generates
  rw [LinearMap.span_singleton_eq_range, LinearMap.range_eq_top]
  exact (hs y hy).2

/-- The stalk ideal of a closed subscheme is the kernel of its stalk map. -/
public theorem idealAt_eq_ker (I : X.IdealSheafData) (y : I.subscheme) :
    idealAt I (I.subschemeι y) = RingHom.ker (I.subschemeι.stalkMap y).hom := by
  let f := I.subschemeι
  change idealAt I (f y) = RingHom.ker (f.stalkMap y).hom
  apply le_antisymm
  · refine iSup₂_le fun U hy => Ideal.map_le_of_le_comap fun a ha => ?_
    change f.stalkMap y (X.presheaf.germ U.val (f y) hy a) = 0
    have hker : a ∈ RingHom.ker (f.app U.val).hom := by
      change a ∈ RingHom.ker (I.subschemeι.app U.val).hom
      rwa [I.ker_subschemeι_app U]
    rw [f.germ_stalkMap_apply, show f.app U.val a = 0 from hker, map_zero]
  · intro a ha
    obtain ⟨U, hyU, a, rfl⟩ := X.presheaf.exists_germ_eq a
    change f.stalkMap y (X.presheaf.germ U (f y) hyU a) = 0 at ha
    rw [f.germ_stalkMap_apply] at ha
    obtain ⟨V, j, hyV, hz⟩ := I.subscheme.toRingedSpace.exists_res_eq_zero_of_germ_eq_zero
      (f ⁻¹ᵁ U) (f.app U a) ⟨y, hyU⟩ ha
    let hf : Topology.IsInducing f := f.isEmbedding.isInducing
    have hyW : f y ∈ U ⊓ hf.functorObj V := ⟨hyU, (hf.mem_functorObj_iff V).2 hyV⟩
    obtain ⟨W, hW, hyW', hWU⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hyW
    let i : W ⟶ U := homOfLE (hWU.trans inf_le_left)
    let j' : f ⁻¹ᵁ W ⟶ V := homOfLE (hf.le_functorObj_iff.mp (hWU.trans inf_le_right))
    have hza : f.app W (X.presheaf.map i.op a) = 0 := calc
      _ = I.subscheme.presheaf.map ((Opens.map f.base).map i).op (f.app U a) :=
        ConcreteCategory.congr_hom (f.naturality i.op) a
      _ = _ := by
        have hi : (Opens.map f.base).map i = j' ≫ j := Subsingleton.elim _ _
        rw [hi, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hz, map_zero]
    let W' : X.affineOpens := ⟨W, hW⟩
    have ha' : X.presheaf.map i.op a ∈ I.ideal W' := by
      rw [← I.ker_subschemeι_app]
      exact hza
    have hm := Ideal.mem_map_of_mem (X.presheaf.germ W (f y) hyW').hom ha'
    rw [show (X.presheaf.germ W (f y) hyW').hom (X.presheaf.map i.op a) =
      X.presheaf.germ U (f y) hyU a from X.presheaf.germ_res_apply i (f y) hyW' a] at hm
    exact le_iSup₂ (f := fun (A : X.affineOpens) (hA : f y ∈ A.val) =>
      (I.ideal A).map (X.presheaf.germ A.val (f y) hA).hom) W' hyW' hm

/-- The stalk ideal is the unit ideal exactly off the support. -/
public theorem not_mem_support_iff_idealAt_eq_top (I : X.IdealSheafData) (x : X) :
    x ∉ I.support ↔ idealAt I x = ⊤ := by
  constructor
  · intro hx
    obtain ⟨U, hU, hxU, _⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
      (show x ∈ (⊤ : X.Opens) from trivial)
    let A : X.affineOpens := ⟨U, hU⟩
    have hxZ := mt (I.mem_support_iff_of_mem (U := A) hxU).mpr hx
    rw [Scheme.mem_zeroLocus_iff] at hxZ
    push Not at hxZ
    obtain ⟨a, ha, hax⟩ := hxZ
    obtain ⟨_, hu⟩ := (X.mem_basicOpen'' a x).mp hax
    apply top_unique
    refine (Ideal.span_singleton_eq_top.mpr hu).ge.trans ?_
    refine Ideal.span_le.mpr ?_
    exact Set.singleton_subset_iff.mpr (le_iSup₂ (f := fun (A : X.affineOpens)
      (hA : x ∈ A.val) => (I.ideal A).map (X.presheaf.germ A.val x hA).hom) A hxU
        (Ideal.mem_map_of_mem (X.presheaf.germ U x hxU).hom ha))
  · intro ht hx
    change x ∈ (I.support : Set X) at hx
    rw [← I.range_subschemeι] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [idealAt_eq_ker] at ht
    have h : (1 : X.presheaf.stalk (I.subschemeι y)) ∈
        RingHom.ker (I.subschemeι.stalkMap y).hom := by rw [ht]; trivial
    have h' : I.subschemeι.stalkMap y 1 = 0 := h
    exact one_ne_zero (by simpa only [map_one] using h')

/-- The support and kernel descriptions of stalk ideals, as in `LineFacts.ideal`. -/
public theorem line_ideal (I : X.IdealSheafData) :
    (∀ x, x ∉ I.support ↔ idealAt I x = ⊤) ∧
      ∀ y, idealAt I (I.subschemeι y) = RingHom.ker (I.subschemeι.stalkMap y).hom :=
  ⟨not_mem_support_iff_idealAt_eq_top I, idealAt_eq_ker I⟩

end AbcDConjecture.Vojta.Comparison
