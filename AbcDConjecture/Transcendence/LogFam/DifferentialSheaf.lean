/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.DiffSh.Universal
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
public import AbcDConjecture.Transcendence.RingSh.SchemeModules
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import AbcDConjecture.Transcendence.Geo.Topos.Push

/-!
# The relative Kähler differential sheaf

For a strict map of pre-log sheaves, the realized sheaf of relative differentials represents
relative derivations into sheaves of modules.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry AbcDConjecture.Transcendence CategoryTheory Opposite
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (map𝒪 secEquiv_app)
open scoped AbcDConjecture.Transcendence.RingSh.Realization

variable {X S : _root_.AlgebraicGeometry.Scheme.{0}} (f : X ⟶ S)

/-- Relative derivations from the structure sheaf of a scheme into a sheaf of modules. -/
abbrev RelDerivation (M : X.Modules) :=
  PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map f.base) M.val f.c

namespace RelDerivation

variable {f} {M N P : X.Modules}

/-- Postcompose a relative derivation with a morphism of sheaves of modules. -/
def post (d : RelDerivation f M) (u : M ⟶ N) : RelDerivation f N :=
  d.postcomp u.val

lemma post_id (d : RelDerivation f M) : d.post (𝟙 _) = d := by ext; rfl

lemma post_comp (d : RelDerivation f M) (u : M ⟶ N) (v : N ⟶ P) :
    d.post (u ≫ v) = (d.post u).post v := by ext; rfl

/-- The target of the derivation represents relative derivations into sheaves of modules. -/
def Universal (d : RelDerivation f M) : Prop :=
  ∀ N, Function.Bijective (d.post (N := N))

lemma universal_of_realized (d : RelDerivation f M)
    (h : ∀ N, Function.Bijective (d.post (N := (modFunctor X).obj N))) : d.Universal := by
  intro N
  let i : (modFunctor X).obj ((modEquivalence X).inverse.obj N) ≅ N :=
    (modEquivalence X).counitIso.app N
  constructor
  · intro u v e
    rw [← cancel_mono i.inv]
    exact (h _).injective (by rw [post_comp, post_comp, e])
  · intro e
    obtain ⟨u, hu⟩ := (h _).surjective (e.post i.inv)
    exact ⟨u ≫ i.hom, by rw [post_comp, hu, ← post_comp, i.inv_hom_id, post_id]⟩

end RelDerivation

/-- Two elements of the same structure sheaf stalk have representatives on a common open. -/
private lemma exists_section_pair {p : X} (x y : (𝒪 X) p) :
    ∃ (U : X.Opens) (v : (TopSite X).ptOver U p) (a b : Γ(X, U)),
      secEquiv X U a p v = x ∧ secEquiv X U b p v = y := by
  obtain ⟨U, u, s, hs⟩ := (𝒪 X).sheets.exists_sec x
  obtain ⟨V, v, i, hi, t, ht⟩ := (𝒪 X).sheets.exists_sec_over u y
  obtain ⟨a, ha⟩ := (secEquiv X V).surjective (s.res i)
  obtain ⟨b, hb⟩ := (secEquiv X V).surjective t
  refine ⟨V, v, a, b, ?_, hb ▸ ht⟩
  rw [ha]
  change s p ((TopSite X).map i p v) = x
  rwa [hi]

variable {f} {N : ModSh.{0, 0, 0} (𝒪 X)} {P : PrelogSh (𝒪 X)} {Q : PrelogSh (𝒪 S)}
  {φ : Q.Map P (map𝒪 f)}

private abbrev ODer (φ : Q.Map P (map𝒪 f)) (N : ModSh (𝒪 X)) :=
  (DiffSh.rel φ).OrdinaryDerivation N

private def dApp (δ : ODer φ N) (U : X.Opens) (a : Γ(X, U)) :
    Γ((modFunctor X).obj N, U) :=
  (modSec X N U).symm (δ.dx.comp (secEquiv X U a))

private lemma modSec_dApp (δ : ODer φ N) (U : X.Opens) (a : Γ(X, U)) :
    modSec X N U (dApp δ U a) = δ.dx.comp (secEquiv X U a) :=
  (modSec X N U).apply_symm_apply _

private lemma dApp_add (δ : ODer φ N) (U : X.Opens) (a b : Γ(X, U)) :
    dApp δ U (a + b) = dApp δ U a + dApp δ U b := by
  apply (modSec X N U).injective
  calc
    _ = δ.dx.comp (secEquiv X U (a + b)) := modSec_dApp δ U _
    _ = δ.dx.comp (secEquiv X U a + secEquiv X U b) :=
      congrArg δ.dx.comp (map_add (secEquiv X U) a b)
    _ = δ.dx.comp (secEquiv X U a) + δ.dx.comp (secEquiv X U b) :=
      Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (δ.spec p).add _ _)
    _ = _ := ((map_add (modSec X N U) _ _).trans
      (congrArg₂ (· + ·) (modSec_dApp δ U a) (modSec_dApp δ U b))).symm

private lemma dApp_mul (δ : ODer φ N) (U : X.Opens) (a b : Γ(X, U)) :
    dApp δ U (a * b) = a • dApp δ U b + b • dApp δ U a := by
  apply (modSec X N U).injective
  calc
    _ = δ.dx.comp (secEquiv X U (a * b)) := modSec_dApp δ U _
    _ = δ.dx.comp (secEquiv X U a * secEquiv X U b) :=
      congrArg δ.dx.comp (map_mul (secEquiv X U) a b)
    _ = secEquiv X U a • δ.dx.comp (secEquiv X U b) +
        secEquiv X U b • δ.dx.comp (secEquiv X U a) :=
      Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (δ.spec p).mul _ _)
    _ = _ := ((map_add (modSec X N U) _ _).trans (congrArg₂ (· + ·)
      ((modSec_smul X N U a _).trans (congrArg (secEquiv X U a • ·) (modSec_dApp δ U b)))
      ((modSec_smul X N U b _).trans (congrArg (secEquiv X U b • ·) (modSec_dApp δ U a))))).symm

private def toRel (δ : ODer φ N) : RelDerivation f ((modFunctor X).obj N) where
  d {U} := AddMonoidHom.mk' (dApp δ U.unop) (dApp_add δ U.unop)
  d_mul {U} a b := dApp_mul δ U.unop a b
  d_map {U V} i a := by
    apply (modSec X N V.unop).injective
    calc
      _ = δ.dx.comp (secEquiv X V.unop (X.presheaf.map i a)) := modSec_dApp δ V.unop _
      _ = (δ.dx.comp (secEquiv X U.unop a)).res i.unop :=
        congrArg δ.dx.comp (secEquiv_res X i.unop a)
      _ = _ := ((modSec_res X N i.unop (dApp δ U.unop a)).trans
        (congrArg (fun s : N.Sec U.unop ↦ s.res i.unop) (modSec_dApp δ U.unop a))).symm
  d_app {V} a := by
    change dApp δ (f ⁻¹ᵁ V.unop) (f.app V.unop a) = 0
    apply (modSec X N (f ⁻¹ᵁ V.unop)).injective
    simp only [dApp, AddEquiv.apply_symm_apply, map_zero, secEquiv_app]
    exact Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (δ.spec p).const ⟨_, rfl⟩)

private def onApp (d : RelDerivation f ((modFunctor X).obj N)) (U : X.Opens) :
    Γ(X, U) →+ N.Sec U :=
  (modSec X N U).toAddMonoidHom.comp (d.d (X := op U))

private lemma onApp_toRel (δ : ODer φ N) (U : X.Opens) (a : Γ(X, U)) :
    onApp (toRel δ) U a = δ.dx.comp (secEquiv X U a) :=
  (modSec X N U).apply_symm_apply _

private lemma onApp_map (d : RelDerivation f ((modFunctor X).obj N)) {U V : X.Opens}
    (i : V ⟶ U) (a : Γ(X, U)) :
    onApp d V (X.presheaf.map i.op a) = (onApp d U a).res i :=
  (congrArg (modSec X N V) (d.d_map i.op a)).trans (modSec_res X N i _)

private lemma toRel_bijective (φ : Q.Map P (map𝒪 f)) :
    Function.Bijective (fun δ : ODer φ N ↦ toRel δ) := by
  constructor
  · intro δ ε e
    apply DiffSh.OrdinaryDerivation.ext
    apply Sheets.Hom.ext
    funext p x
    obtain ⟨U, v, s, rfl⟩ := (𝒪 X).sheets.exists_sec x
    obtain ⟨a, rfl⟩ := (secEquiv X U).surjective s
    let ev (s : N.Sec U) := s.app p v
    exact congrArg ev ((onApp_toRel δ U a).symm.trans
      ((congrArg (fun d ↦ onApp d U a) e).trans (onApp_toRel ε U a)))
  · intro d
    let g : (𝒪 X).sheets.Hom N.sheets :=
      Sheets.ofCharts (fun U s ↦ onApp d U ((secEquiv X U).symm s)) (by
        intro U V i s
        refine (congrArg (onApp d V) ((secEquiv X V).symm_apply_eq.mpr ?_)).trans
          (onApp_map d i _)
        rw [secEquiv_res, RingEquiv.apply_symm_apply])
    have h (U : X.Opens) (a : Γ(X, U)) : g.comp (secEquiv X U a) = onApp d U a :=
      (Sheets.ofCharts_comp _ _ _).trans (congrArg (onApp d U) ((secEquiv X U).symm_apply_apply a))
    refine ⟨⟨g, ?_⟩, ?_⟩
    · intro p
      constructor
      · intro x y
        obtain ⟨U, v, a, b, rfl, rfl⟩ := exists_section_pair x y
        have e := (h U (a + b)).trans (map_add (onApp d U) a b)
        rw [map_add (secEquiv X U), ← h U a, ← h U b] at e
        exact congrArg (fun s : N.Sec U ↦ s.app p v) e
      · intro x y
        obtain ⟨U, v, a, b, rfl, rfl⟩ := exists_section_pair x y
        have e : onApp d U (a * b) = secEquiv X U a • onApp d U b +
            secEquiv X U b • onApp d U a := by
          exact (congrArg (modSec X N U) (d.d_mul (X := op U) a b)).trans
            ((map_add (modSec X N U) _ _).trans
              (congrArg₂ (· + ·) (modSec_smul X N U a _) (modSec_smul X N U b _)))
        have e := (h U (a * b)).trans e
        rw [map_mul (secEquiv X U), ← h U a, ← h U b] at e
        exact congrArg (fun s : N.Sec U ↦ s.app p v) e
      · rintro _ ⟨x, rfl⟩
        obtain ⟨V, v, s, rfl⟩ := (𝒪 S).sheets.exists_sec x
        obtain ⟨a, rfl⟩ := (secEquiv S V).surjective s
        have e : onApp d (f ⁻¹ᵁ V) (f.app V a) = 0 :=
          (congrArg (modSec X N (f ⁻¹ᵁ V)) (d.d_app (X := op V) a)).trans (map_zero _)
        have e := (h _ _).trans e
        rw [secEquiv_app] at e
        exact congrArg (fun s : N.Sec (f ⁻¹ᵁ V) ↦ s.app p v) e
      · exact False.elim
    · apply PresheafOfModulesOfCommRing.Derivation.ext
      funext U
      apply AddMonoidHom.ext
      intro a
      apply (modSec X N U.unop).injective
      exact (onApp_toRel _ _ _).trans (h _ _)

/-- The relative derivation into the realized sheaf of differential forms. -/
@[no_expose] def relativeDx (φ : Q.Map P (map𝒪 f)) :
    RelDerivation f ((modFunctor X).obj (DiffSh.rel φ).omega) :=
  toRel (φ := φ) (DiffSh.rel φ).derivation.ordinary

/-- For a strict map of prelog sheaves, the realized differential sheaf is universal
for relative derivations into sheaves of modules. -/
theorem relativeDx_universal (h : φ.IsStrict) : (relativeDx φ).Universal := by
  refine (relativeDx φ).universal_of_realized (fun N ↦ ?_)
  have hpost (u : (DiffSh.rel φ).omega.Hom N) :
      (relativeDx φ).post ((modFunctor X).map u) =
        toRel (φ := φ) (((DiffSh.rel φ).derivation.postcomp u).ordinary) := by
    apply PresheafOfModulesOfCommRing.Derivation.ext
    funext U
    apply AddMonoidHom.ext
    intro a
    apply (modSec X N U.unop).injective
    calc
      _ = u.sec U.unop (onApp (relativeDx φ) U.unop a) :=
        modSec_map X u U.unop ((relativeDx φ).d (X := U) a)
      _ = u.sec U.unop ((DiffSh.rel φ).derivation.ordinary.dx.comp (secEquiv X U.unop a)) :=
        congrArg (u.sec U.unop) (onApp_toRel (DiffSh.rel φ).derivation.ordinary U.unop a)
      _ = (((DiffSh.rel φ).derivation.postcomp u).ordinary).dx.comp (secEquiv X U.unop a) := rfl
      _ = _ := (onApp_toRel _ _ _).symm
  have hb : Function.Bijective
      (fun u : (DiffSh.rel φ).omega.Hom N ↦ (relativeDx φ).post ((modFunctor X).map u)) :=
    (funext hpost).symm ▸ (toRel_bijective φ).comp (DiffSh.ordinary_universal h N)
  exact (Function.Bijective.of_comp_iff _
    ⟨(modFunctor X).map_injective, (modFunctor X).map_surjective⟩).mp hb

end AbcDConjecture.AlgebraicGeometry.Scheme
