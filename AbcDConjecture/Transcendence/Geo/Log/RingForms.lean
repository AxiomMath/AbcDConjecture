/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Deep.Frob.Localized
public import AbcDConjecture.Transcendence.Geo.Log.Family
public import AbcDConjecture.Transcendence.Geo.Log.FormsSh
public import AbcDConjecture.Transcendence.Geo.Log.OmegaBC
public import AbcDConjecture.Transcendence.Geo.ModSh.Sections
public import AbcDConjecture.Transcendence.Geo.QC.AffineModel
public import AbcDConjecture.Transcendence.Geo.QC.Defs
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
public import Mathlib.AlgebraicGeometry.AffineScheme
import AbcDConjecture.Transcendence.Deep.Frob.LocOmega
import AbcDConjecture.Transcendence.Geo.Log.Diff
import AbcDConjecture.Transcendence.Geo.Log.Kaehler
import AbcDConjecture.Transcendence.Geo.Log.Ordinary
import AbcDConjecture.Transcendence.Geo.ModSh.TopMap
import AbcDConjecture.Transcendence.Geo.QC.BaseChange
import AbcDConjecture.Transcendence.Geo.TopSite.Basic
import AbcDConjecture.Transcendence.Geo.Topos.Defs
import Mathlib.Topology.Neighborhoods

/-!
# Ordinary one-forms in affine coordinates

A ring of coordinates maps its module of ordinary relative differentials into
sections of the sheaf of logarithmic one-forms. Under strictness, the local
coordinate models are ordinary models of the logarithmic stalks.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (𝒪 secEquiv secEquiv_res)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (map𝒪 secEquiv_app)

namespace AbcDConjecture.Transcendence

namespace ModSh

variable {S : Site} {R : RingSh S} (M : ModSh R)
  {A D : Type*} [CommRing A] [AddCommGroup D] [Module A D]
  {U : S.Obj} (φ : A →+* R.Sec U)

/-- Define a semilinear map into sections by giving compatible maps at each stalk. -/
def intoSec
    (f : (p : S.pt) → (x : S.ptOver U p) → D →ₛₗ[(R.germ U p x).comp φ] M p)
    (h : ∀ a, M.sheets.Good (fun p x => f p x a)) :
    D →ₛₗ[φ] M.Sec U where
  toFun a := M.sheets.mkSec _ (h a)
  map_add' _ _ := Sheets.Hom.ext (funext fun p => funext fun x => map_add (f p x) ..)
  map_smul' _ _ := Sheets.Hom.ext (funext fun p => funext fun x => (f p x).map_smulₛₗ ..)

end ModSh

namespace Diff.OmegaBC

/-- Strict relative logarithmic one-forms agree with ordinary relative one-forms. -/
lemma rel_ordinary {A B : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} {P : Prelog A} {Q : Prelog B} {φ : P.Hom Q f}
    (h : φ.IsStrict) :
    (Diff.over (Prelog.triv B) f).OmegaBC (Diff.rel φ) (Prelog.trivHom _ (RingHom.id B)) :=
  ⟨(Diff.rel φ).ordinary_allows,
    IsBC.of_bijective _ Function.surjective_id (Diff.rel_ordinary_bijective h)⟩

end Diff.OmegaBC

namespace LogFam

variable {S : LogSch} {A B : Type} [CommRing A] [CommRing B]

/-- The ordinary relative differential presentation of a ring map. -/
abbrev rd (f : A →+* B) := Diff.over (Prelog.triv B) f

/-- An affine coordinate ring mapping into sections, with the base ring constant for `d`. -/
@[ext]
structure RingCoord (X : LogFam S) (U : X.X.Opens) (f : A →+* B) where
  ring : B →+* (𝒪 X.X).Sec U
  const (a : A) (p : X.X) (hp) : (X.diff.stalk p).dx (ring (f a) p hp) = 0

namespace RingCoord

variable {X : LogFam S} {U : X.X.Opens} {f : A →+* B} (c : X.RingCoord U f)

/-- Evaluate coordinates at a stalk. -/
def stalk (p : X.X) (hp : (TopSite X.X).ptOver U p) : B →+* X.X.presheaf.stalk p :=
  ((𝒪 X.X).germ U p hp).comp c.ring

lemma stalk_apply (p hp) (b : B) : c.stalk p hp b = c.ring b p hp := rfl

/-- The coordinate map sends relative constants to relative constants. -/
lemma allows (p hp) :
    (rd f).Allows (X.diff.stalk p) (Prelog.trivHom _ (c.stalk p hp)) :=
  Diff.allows_over (fun a => c.const a p hp)

/-- Evaluation of a coordinate one-form is regular on the open. -/
lemma secOmega_good (w : (rd f).Omega) :
    X.diff.omega.sheets.Good (fun p hp => (c.allows p hp).omegaMap w) := by
  induction w using Diff.triv_induction with
  | dx b =>
    refine (X.diff.map_dx (c.ring b).good).congr fun p hp => ?_
    rw [Diff.Allows.omegaMap_dx, c.stalk_apply]
  | add u v hu hv =>
    refine (X.diff.omega.good_add hu hv).congr fun p hp => ?_
    exact (map_add (c.allows p hp).omegaMap u v).symm
  | smul b w hw =>
    refine (X.diff.omega.good_smul (c.ring b).good hw).congr fun p hp => ?_
    exact ((c.allows p hp).omegaMap.map_smulₛₗ b w).symm

/-- Ordinary one-forms in the coordinate ring give sections of logarithmic one-forms. -/
def secOmega : (rd f).Omega →ₛₗ[c.ring] X.diff.omega.Sec U :=
  X.diff.omega.intoSec c.ring (fun p hp => (c.allows p hp).omegaMap) c.secOmega_good

/-- The coordinate module of one-forms models the logarithmic one-forms at every stalk. -/
def IsModel : Prop :=
  ∀ p hp, (rd f).OmegaBC (X.diff.stalk p) (Prelog.trivHom _ (c.stalk p hp))

/-- A model over an affine open with the full section ring as coordinate ring. -/
structure AffineModel : Prop where
  model : c.IsModel
  affine : IsAffineOpen U
  bij : Function.Bijective c.ring

/-- The stalk description is a module model for the sheaf of one-forms. -/
lemma IsModel.omega {c : X.RingCoord U f} (h : c.IsModel) :
    X.diff.omega.Models U c.ring c.secOmega :=
  ⟨fun p hp => (h p hp).bc⟩

/-- At strict points, an ordinary base-change model is also a logarithmic model. -/
lemma isModel_of_ordinaryBC (strict : ∀ p ∈ U, (X.π.log.stalk p).IsStrict)
    (h : ∀ p hp, (rd f).OmegaBC (X.diff.stalk p).ordinary
      (Prelog.trivHom _ (c.stalk p hp))) : c.IsModel := by
  intro p hp
  exact (Diff.OmegaBC.rel_ordinary (strict p hp.down)).comp (h p hp)

/-- Localized pushout squares at all strict stalks give a model. -/
lemma isModel_of_strict (strict : ∀ p ∈ U, (X.π.log.stalk p).IsStrict)
    (sq : ∀ p hp, ∃ a, RingHom.LocalizedPushout f a (c.stalk p hp) (X.π.hom.stalkMap p).hom) :
    c.IsModel := by
  apply c.isModel_of_ordinaryBC strict
  intro p hp
  obtain ⟨_, h⟩ := sq p hp
  exact h.omegaBC

end RingCoord

variable {X : LogFam S} {U : X.X.Opens} {V : S.X.Opens} {f : A →+* B}

/-- Coordinates from a commutative square of section-ring maps. -/
def squareCoord (e : U ≤ X.π.hom ⁻¹ᵁ V)
    (α : A →+* (𝒪 S.X).Sec V) (β : B →+* (𝒪 X.X).Sec U)
    (h : β.comp f = ((map𝒪 X.π.hom).appLE e).comp α) : X.RingCoord U f where
  ring := β
  const a p hp := by
    rw [← RingHom.comp_apply, h]
    exact Diff.rel_dx _ _

end LogFam
end AbcDConjecture.Transcendence

namespace AbcDConjecture.AlgebraicGeometry.Scheme.Hom

/-- Section-ring identification commutes with pullback and restriction. -/
lemma secEquiv_appLE {X Y : _root_.AlgebraicGeometry.Scheme.{0}}
    (g : X ⟶ Y) {U : X.Opens} {V : Y.Opens} (e : U ≤ g ⁻¹ᵁ V) (s : Γ(Y, V)) :
    secEquiv X U (g.appLE V U e s) = (map𝒪 g).appLE e (secEquiv Y V s) := by
  refine (secEquiv_res X (homOfLE e) (g.app V s)).trans ?_
  rw [secEquiv_app]
  rfl

end AbcDConjecture.AlgebraicGeometry.Scheme.Hom

namespace AbcDConjecture.Transcendence.LogFam

variable {S : LogSch} {X : LogFam S} {U : X.X.Opens} {V : S.X.Opens}

/-- The section rings of the source and base opens provide coordinates. -/
def appCoord (X : LogFam S) {U : X.X.Opens} (e : U ≤ X.π.hom ⁻¹ᵁ V) :
    X.RingCoord U (X.π.hom.appLE V U e).hom :=
  squareCoord e (secEquiv S.X V).toRingHom (secEquiv X.X U).toRingHom
    (RingHom.ext (AbcDConjecture.AlgebraicGeometry.Scheme.Hom.secEquiv_appLE X.π.hom e))

/-- The square from section rings on the two opens to their stalks commutes. -/
lemma appCoord_comm (e : U ≤ X.π.hom ⁻¹ᵁ V) (p : X.X) (hp : (TopSite X.X).ptOver U p) :
    ((X.appCoord e).stalk p hp).comp (X.π.hom.appLE V U e).hom =
      (X.π.hom.stalkMap p).hom.comp (S.X.presheaf.germ V (X.π.hom p) (e hp.down)).hom := by
  apply RingHom.ext
  intro s
  change secEquiv X.X U (X.π.hom.appLE V U e s) p hp =
    (X.π.hom.stalkMap p).hom ((S.X.presheaf.germ V (X.π.hom p) (e hp.down)).hom s)
  refine (congrArg (fun t : (𝒪 X.X).Sec U => t p hp)
    (AbcDConjecture.AlgebraicGeometry.Scheme.Hom.secEquiv_appLE X.π.hom e s)).trans ?_
  rfl

/-- On affine opens the two vertical maps in the section-to-stalk square are
localizations. At strict points this gives an ordinary affine model. -/
lemma affineModel_appCoord (e : U ≤ X.π.hom ⁻¹ᵁ V)
    (strict : ∀ p ∈ U, (X.π.log.stalk p).IsStrict)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) : (X.appCoord e).AffineModel := by
  refine ⟨(X.appCoord e).isModel_of_strict strict (fun p hp => ?_), hU,
    (secEquiv X.X U).bijective⟩
  refine ⟨(S.X.presheaf.germ V (X.π.hom p) (e hp.down)).hom,
    RingHom.LocalizedPushout.of_localization (appCoord_comm e p hp)
      (hV.primeIdealOf ⟨X.π.hom p, e hp.down⟩).asIdeal.primeCompl
      (hU.primeIdealOf ⟨p, hp.down⟩).asIdeal.primeCompl
      (hV.isLocalization_stalk ⟨X.π.hom p, e hp.down⟩)
      (hU.isLocalization_stalk ⟨p, hp.down⟩)⟩

open Filter Topology in
/-- A point with strictness on a neighborhood lies in an affine open of strict points
that maps into an affine open of the base. -/
lemma exists_strict_affines (p : X.X) (strict : ∀ᶠ q in 𝓝 p, (X.π.log.stalk q).IsStrict) :
    ∃ (V : S.X.Opens) (U : X.X.Opens) (_ : U ≤ X.π.hom ⁻¹ᵁ V),
      IsAffineOpen V ∧ IsAffineOpen U ∧ p ∈ U ∧ ∀ q ∈ U, (X.π.log.stalk q).IsStrict := by
  obtain ⟨V, hV, hp, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := X.π.hom p) trivial
  have hn := inter_mem strict ((X.π.hom ⁻¹ᵁ V).isOpen.mem_nhds hp)
  obtain ⟨U, hU, hpu, hsub⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨_, isOpen_interior⟩) (mem_interior_iff_mem_nhds.mpr hn)
  have hle := hsub.trans interior_subset
  exact ⟨V, U, fun q hq => (hle hq).2, hV, hU, hpu, fun q hq => (hle hq).1⟩

end AbcDConjecture.Transcendence.LogFam
