/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Ideal.Defs
public import AbcDConjecture.Transcendence.Geo.ModSh.Exterior
public import AbcDConjecture.Transcendence.Geo.ModSh.VB
public import AbcDConjecture.Transcendence.ModSh.TensorOperations
public import AbcDConjecture.Transcendence.RingSh.SchemeModules
public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Geometry.Logarithmic.BoundaryLine
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.QC.Finite
import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
import AbcDConjecture.Transcendence.Geo.TopSite.Local
import AbcDConjecture.Transcendence.Geo.TopSite.Reg
import AbcDConjecture.Transcendence.Geo.Topos.Basic
import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Iso
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Sets.Closeds

/-!
# Realization of exterior powers and vector bundles

The realization of a concrete module preserves alternating maps, exterior powers and the local
sections exhibiting a finite-rank basis. The realized boundary line has a global section cutting
out the effective Cartier divisor.
-/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Opposite AbcDConjecture.Transcendence
open AbcDConjecture.AlgebraicGeometry.Scheme (𝒪 modFunctor modEquivalence modSec modStalk
  modStalk_germ secEquiv secEquiv_res)
open scoped RingSh.Realization

namespace AbcDConjecture.Vojta.Geometry.BoundaryProperties

variable {X : Scheme.{0}} {n : ℕ} {M N : ModSh.{0, 0, 0} (𝒪 X)}

private def ofSecAlt (a : M.SecAlt N (Fin n)) :
    Vojta.Alt ((modFunctor X).obj M) ((modFunctor X).obj N) n where
  app U :=
    { toFun := a.app U
      map_update_add' := (a.app U).map_update_add'
      map_update_smul' v i c x := (a.app U).map_update_smul' v i (secEquiv X U c) x
      map_eq_zero_of_eq' := (a.app U).map_eq_zero_of_eq' }
  natural i v := (a.naturality i v).symm

private def toSecAlt (a : Vojta.Alt ((modFunctor X).obj M) ((modFunctor X).obj N) n) :
    M.SecAlt N (Fin n) where
  app U :=
    { toFun := a.app U
      map_update_add' := (a.app U).map_update_add'
      map_update_smul' v i c x := by
        obtain ⟨c, rfl⟩ := (secEquiv X U).surjective c
        exact (a.app U).map_update_smul' v i c x
      map_eq_zero_of_eq' := (a.app U).map_eq_zero_of_eq' }
  naturality i v := (a.natural i v).symm

/-- Alternating maps on concrete sections are precisely alternating maps of the realized sheaves. -/
public def altEquiv : M.SecAlt N (Fin n) ≃
    Vojta.Alt ((modFunctor X).obj M) ((modFunctor X).obj N) n where
  toFun := ofSecAlt
  invFun := toSecAlt
  left_inv _ := rfl
  right_inv _ := rfl

private def postAlt {A P Q : X.Modules} (a : Vojta.Alt A P n) (h : P ⟶ Q) : Vojta.Alt A Q n where
  app U :=
    let l : Γ(P, U) →ₗ[Γ(X, U)] Γ(Q, U) :=
      { (h.app U).hom with map_smul' := h.app_smul }
    l.compAlternatingMap (a.app U)
  natural i v :=
    (ConcreteCategory.congr_hom (h.mapPresheaf.naturality i.op).symm (a.app _ v)).trans
      (congrArg (fun t ↦ h.app _ t) (a.natural i v))

/-- Realizing the concrete exterior power gives a sheaf with the exterior universal property. -/
public lemma exterior {P : X.Modules} (i : (modFunctor X).obj (M.exterior n) ≅ P) :
    Vojta.IsExteriorPower ((modFunctor X).obj M) P n := by
  let a := altEquiv (M.wedgeSh n).toSecAlt
  refine ⟨postAlt a i.hom, fun Q b ↦ ?_⟩
  let j := (modEquivalence X).counitIso.app Q
  let e : (M.exterior n).Hom ((modEquivalence X).inverse.obj Q) ≃
      ((modFunctor X).obj (M.exterior n) ⟶ (modFunctor X).obj ((modEquivalence X).inverse.obj Q)) :=
    Equiv.ofBijective (modFunctor X).map
      ⟨(modFunctor X).map_injective, (modFunctor X).map_surjective⟩
  let E := (i.symm.homCongr j.symm).trans
    (e.symm.trans ((M.exteriorUniversal _ n).trans altEquiv))
  have he (h : P ⟶ Q) (U : X.Opens) (v : Fin n → Γ((modFunctor X).obj M, U)) :
      (E h).app U v = j.inv.app U (h.app U (i.hom.app U (a.app U v))) := by
    let k := e.symm ((i.symm.homCongr j.symm) h)
    have eh : (modFunctor X).map k = (i.symm.homCongr j.symm) h :=
      e.apply_symm_apply ((i.symm.homCongr j.symm) h)
    have hsec : (E h).app U v = ((modFunctor X).map k).app U (a.app U v) :=
      ModSh.exteriorUniversal_app k U v
    exact hsec.trans ((congrArg (fun l ↦ l.app U (a.app U v)) eh).trans rfl)
  obtain ⟨h, hh⟩ := E.surjective (postAlt b j.inv)
  refine ⟨h, fun U v ↦ ?_, fun r hr ↦
    E.injective ((show E r = postAlt b j.inv from ?_).trans hh.symm)⟩
  · apply (ConcreteCategory.bijective_of_isIso (j.inv.app U)).injective
    exact (he h U v).symm.trans (congrArg (fun c ↦ c.app U v) hh)
  · have ha : (E r).app = (postAlt b j.inv).app := by
      funext U
      ext v
      exact (he r U v).trans (congrArg (fun t ↦ j.inv.app U t) (hr U v))
    generalize E r = c at ha ⊢
    generalize postAlt b j.inv = d at ha ⊢
    cases c; cases d
    cases ha
    rfl

open Topology Filter

/-- A concrete regular section realizes to a section with the same germs. -/
public lemma sections {U : X.Opens} {s : M.Raw} (hs : M.sheets.RegOn (U : Set X) s) :
    ∃ t : Γ((modFunctor X).obj M, U), ∀ x (hx : x ∈ U),
      modStalk X M x (((modFunctor X).obj M).presheaf.germ U x hx t) = s x :=
  ⟨M.sheets.mkSec _ (Sheets.regOn_iff_good.mp hs), fun x hx ↦ modStalk_germ X M U x hx _⟩

/-- Concrete local frames give local sections that form a basis in every stalk. -/
public lemma locFree (h : M.VBOfRank n) : Vojta.IsLocallyFreeOfRank ((modFunctor X).obj M) n := by
  intro x
  obtain ⟨s, hs, e⟩ := ModSh.freeAt_iff_basis.mp (h x)
  have he : ∀ᶠ y : X in 𝓝 x, (∀ i, M.RegAt y (s i)) ∧
      ∃ b : Module.Basis (Fin n) (X.presheaf.stalk y) (M y), ∀ i, b i = s i y :=
    Eventually.and (eventually_all.mpr fun i ↦ Sheets.RegAt.eventually (hs i)) e
  obtain ⟨U, hU, hO, hx⟩ := mem_nhds_iff.mp he
  choose t ht using fun i ↦ sections (M := M) (U := ⟨U, hO⟩) (s := s i)
    (fun _ hy ↦ (hU hy).1 i)
  refine ⟨⟨U, hO⟩, hx, t, fun y hy ↦ ?_⟩
  obtain ⟨b, hb⟩ := (hU hy).2
  refine ⟨b.map (modStalk X M y).symm, fun i ↦ ?_⟩
  calc
    _ = (modStalk X M y).symm (b i) := Module.Basis.map_apply _ _ _
    _ = (modStalk X M y).symm (s i y) := congrArg _ (hb i)
    _ = _ := (modStalk X M y).symm_apply_eq.mpr (ht i y hy).symm

/-- A framed line realizes to a locally trivial line sheaf. -/
public lemma isLine (L : AbcDConjecture.AlgebraicGeometry.Scheme.Line X) :
    Vojta.IsLine (Bridge.sheaf L) := by
  intro x
  obtain ⟨u, hu⟩ := L.exists_frame x
  obtain ⟨U, hxU, hU⟩ := hu.exists_regOn
  refine ⟨U, hxU, ⟨?_⟩⟩
  let R := X.ringCatSheaf.over U
  let A := SheafOfModules.unit R
  let B := SheafOfModules.over (Bridge.sheaf L) U
  let g (V : (Over U)ᵒᵖ) : Γ(Bridge.sheaf L, V.unop.left) :=
    L.toMod.sheets.mkSec (fun y _ ↦ u.val y)
      (Sheets.regOn_iff_good.mp (fun y hy ↦ hU (V.unop.hom.le hy)))
  let eqv (V : (Over U)ᵒᵖ) : A.val.obj V ≃ₗ[R.obj.obj V] B.val.obj V := by
    apply LinearEquiv.ofBijective (LinearMap.toSpanSingleton (R.obj.obj V) (B.val.obj V) (g V))
    let W := V.unop.left
    change Function.Bijective (fun r : Γ(X, W) ↦ r • g V)
    constructor
    · intro r s h
      apply (secEquiv X W).injective
      apply Sheets.Hom.ext
      funext y hy
      apply (LineBundle.isUnit_apply u y).isRegular.right
      exact congrArg (fun t : Γ(Bridge.sheaf L, W) ↦ modSec X L.toMod W t y hy) h
    · intro t
      let t' := modSec X L.toMod W t
      let a : (𝒪 X).Raw := t'.extend
      have ht : L.RegOn W a := t'.regOn_extend
      have hm : (𝒪 X).sheets.RegOn (W : Set X) ((u⁻¹).val * a) :=
        fun _ hy ↦ (hU (V.unop.hom.le hy)).frame_iff.mp (ht hy)
      refine ⟨(secEquiv X W).symm hm.sec, ?_⟩
      apply (modSec X L.toMod W).injective
      apply Sheets.Hom.ext
      funext y hy
      change secEquiv X W ((secEquiv X W).symm hm.sec) y hy * u.val y = t' y hy
      rw [RingEquiv.apply_symm_apply, Sheets.RegOn.sec_app, Pi.mul_apply,
        show a y = t' y hy from t'.extend_of_mem hy.down,
        mul_right_comm, ← Pi.mul_apply, Units.inv_mul]
      exact one_mul _
  refine ((SheafOfModules.fullyFaithfulForget R).preimageIso (X := A) (Y := B)
    (PresheafOfModules.isoMk (fun V ↦ (eqv V).toModuleIso) ?_)).symm
  intro V W f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  apply Sheets.Hom.ext
  funext y hy
  let j := (Over.forget U).map f.unop
  change secEquiv X W.unop.left (X.presheaf.map j.op r) y hy * u.val y =
    secEquiv X V.unop.left r y ⟨j.le hy.down⟩ * u.val y
  exact congrArg (fun t : (𝒪 X).Sec W.unop.left ↦ t y hy * u.val y) (secEquiv_res X j r)

open _root_.AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData (IsCartier)
open TopologicalSpace (Closeds)

/-- The realized boundary line has a global section whose germs regularly cut out the divisor. -/
public lemma divisor {D : Set X} (hc : IsCartier (vanishingIdeal (Closeds.closure D))) :
    Vojta.LineOf (vanishingIdeal (Closeds.closure D)) (Bridge.sheaf (boundaryLine D)) := by
  have h := cuts_boundary hc
  obtain ⟨t, ht⟩ := sections (M := (boundaryLine D).toMod) (U := ⊤) (s := boundarySection D)
    (fun x _ ↦ h.reg x)
  refine ⟨isLine _, t, fun x ↦ ⟨Bridge.trivialization _ x, ?_⟩⟩
  have he : Bridge.trivialization (boundaryLine D) x
      ((Bridge.sheaf (boundaryLine D)).presheaf.germ ⊤ x trivial t) = boundarySection D x :=
    ht x trivial
  dsimp only
  rw [he]
  exact ⟨h.stalk x, h.regular hc x⟩

end AbcDConjecture.Vojta.Geometry.BoundaryProperties
