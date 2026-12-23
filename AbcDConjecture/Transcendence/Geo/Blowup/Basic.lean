/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Blowup.Atlas
public import AbcDConjecture.Transcendence.Geo.Ideal.Basic
public import AbcDConjecture.Transcendence.Geo.Ideal.Defs
public import AbcDConjecture.Transcendence.Geo.Ideal.FG
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.Sets.OpenCover
import Mathlib.Algebra.Ring.NonZeroDivisors
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Data.Set.Image
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # Blowups

We define the universal-property predicate `IsBlowup`, prove compatibility with flat base
change, and describe the chart opens where a subideal generates the pullback of the center.
-/

@[expose] public section
noncomputable section

open AbcDConjecture CategoryTheory Limits
open AbcDConjecture.Transcendence.TerminalAtlas
open _root_.AlgebraicGeometry

namespace AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData

open _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X Y Z W : Scheme.{u}}

/-- A blowup of the ideal `I`: a terminal test making the ideal effective Cartier. -/
structure IsBlowup (I : X.IdealSheafData) (p : Y ⟶ X) : Prop where
  isCartier : IsCartier (I.comap p)
  universal {Z : Scheme.{u}} (f : Z ⟶ X) (hf : IsCartier (I.comap f)) :
    ∃! g, g ≫ p = f

/-- The problem to which we apply terminal atlas gluing. -/
def blowupProblem (I : X.IdealSheafData) : Problem X where
  good p := IsCartier (I.comap p)
  comp_open g _ _ h := by
    rw [comap_comp]
    exact h.comap g
  of_local p h := isCartier_of_openImmersion fun y ↦ by
    obtain ⟨Z, g, hg, hy, h⟩ := h y
    rw [comap_comp] at h
    exact ⟨Z, g, hg, hy, h⟩

lemma isBlowup_iff (I : X.IdealSheafData) (p : Y ⟶ X) :
    IsBlowup I p ↔ Final (P := blowupProblem I) ⊤ p :=
  ⟨fun h ↦ ⟨h.isCartier, fun _ ↦ trivial, fun f hf _ ↦ h.universal f hf⟩,
    fun h ↦ ⟨h.good, fun f hf ↦ h.lift f hf (fun _ ↦ trivial)⟩⟩

variable {I : X.IdealSheafData} {p : Y ⟶ X}

namespace IsBlowup

lemma final (h : IsBlowup I p) : Final (P := blowupProblem I) ⊤ p :=
  (isBlowup_iff I p).mp h

/-- The unique lift of a test map through a blowup. -/
def lift (h : IsBlowup I p) (f : Z ⟶ X) (hf : IsCartier (I.comap f)) : Z ⟶ Y :=
  (h.universal f hf).exists.choose

@[reassoc (attr := simp)]
lemma lift_fac (h : IsBlowup I p) (f : Z ⟶ X) (hf : IsCartier (I.comap f)) :
    h.lift f hf ≫ p = f :=
  (h.universal f hf).exists.choose_spec

lemma unique (h : IsBlowup I p) {f : Z ⟶ X} (hf : IsCartier (I.comap f))
    {g g' : Z ⟶ Y} (hg : g ≫ p = f) (hg' : g' ≫ p = f) : g = g' :=
  (h.universal f hf).unique hg hg'

lemma isIso (h : IsBlowup I p) {q : Z ⟶ X} (hq : IsBlowup I q)
    (g : Z ⟶ Y) (hg : g ≫ p = q) : IsIso g :=
  h.final.isIso hq.final g hg

lemma id (h : IsCartier I) : IsBlowup I (𝟙 X) :=
  ⟨by rwa [comap_id], fun f _ ↦ ⟨f, Category.comp_id _, fun g hg ↦
    (Category.comp_id g).symm.trans hg⟩⟩

lemma isIso_of_isCartier (hp : IsBlowup I p) (h : IsCartier I) : IsIso p :=
  (id h).isIso hp p (Category.comp_id _)

/-- A pullback of a blowup still satisfies the universal property if it makes the
pulled-back center effective Cartier. -/
lemma baseChange (h : IsBlowup I p) {g : Z ⟶ X} {i : W ⟶ Y} {q : W ⟶ Z}
    (sq : IsPullback i q p g) (he : IsCartier ((I.comap g).comap q)) :
    IsBlowup (I.comap g) q where
  isCartier := he
  universal f hf := by
    rw [← comap_comp] at hf
    refine ⟨sq.lift (h.lift _ hf) f (h.lift_fac ..), sq.lift_snd .., fun a ha ↦ ?_⟩
    change a ≫ q = f at ha
    refine sq.hom_ext ?_ (ha.trans (sq.lift_snd ..).symm)
    rw [sq.lift_fst]
    exact h.unique hf (by rw [Category.assoc, sq.w, ← Category.assoc, ha]) (h.lift_fac ..)

lemma baseChangeFlat (h : IsBlowup I p) {g : Z ⟶ X} {i : W ⟶ Y} {q : W ⟶ Z}
    (sq : IsPullback i q p g) [Flat g] : IsBlowup (I.comap g) q := by
  have : Flat i := MorphismProperty.of_isPullback sq.flip inferInstance
  apply h.baseChange sq
  rw [← comap_comp, ← sq.w, comap_comp]
  exact h.isCartier.comap i

lemma isPullback_of_snd {g : Z ⟶ X} {i : W ⟶ Y} {q : W ⟶ Z}
    (h : IsBlowup (I.comap g) (pullback.snd p g)) (h' : IsBlowup (I.comap g) q)
    (e : i ≫ p = q ≫ g) : IsPullback i q p g := by
  have := h.isIso h' _ (pullback.lift_snd i q e)
  exact .of_iso_pullback ⟨e⟩ (asIso (pullback.lift i q e))
    (pullback.lift_fst i q e) (pullback.lift_snd i q e)

lemma isPullback (h : IsBlowup I p) {g : Z ⟶ X} [Flat g] {i : W ⟶ Y} {q : W ⟶ Z}
    (h' : IsBlowup (I.comap g) q) (e : i ≫ p = q ≫ g) :
    IsPullback i q p g :=
  isPullback_of_snd (h.baseChangeFlat (IsPullback.of_hasPullback p g)) h' e

lemma restrict (h : IsBlowup I p) (U : X.Opens) :
    IsBlowup (I.comap U.ι) (p ∣_ U) :=
  h.baseChangeFlat (isPullback_morphismRestrict p U).flip

lemma isIso_restrict (h : IsBlowup I p) (U : X.Opens)
    (hu : ∀ x ∈ U, x ∉ I.support) : IsIso (p ∣_ U) := by
  have he : I.comap U.ι = ⊤ := by
    rw [← support_eq_bot_iff, support_comap, ← le_bot_iff]
    exact fun x hx ↦ False.elim (hu x.1 x.2 hx)
  apply (h.restrict U).isIso_of_isCartier
  rw [he]
  exact isCartier_top

end IsBlowup

namespace Blowup

variable (I)

/-- Test maps landing in an open subscheme. -/
def overOpen (i : Z ⟶ X) [IsOpenImmersion i] : Condition (blowupProblem I) where
  atPoint p y := p y ∈ Set.range i
  isOpen {_ p} _ := i.isOpenEmbedding.isOpen_range.preimage p.continuous
  natural _ _ _ e _ := by cases e; rfl

lemma covers_openCover (𝒰 : OpenCover.{u} X) : Covers (fun i ↦ overOpen I (𝒰.f i)) :=
  fun _ p _ y ↦ 𝒰.exists_eq (p y)

variable {I}

/-- Terminal chart over an open by blowing up that open. -/
lemma final_overOpen (i : Z ⟶ X) [IsOpenImmersion i] {q : W ⟶ Z}
    (h : IsBlowup (I.comap i) q) : Final (overOpen I i) (q ≫ i) where
  good := show IsCartier (I.comap (q ≫ i)) from by rw [comap_comp]; exact h.isCartier
  holds w := ⟨q w, rfl⟩
  lift f hf hc := by
    let g := IsOpenImmersion.lift i f (Set.range_subset_iff.mpr hc)
    have hg : g ≫ i = f := IsOpenImmersion.lift_fac ..
    have he : IsCartier ((I.comap i).comap g) := by rw [← comap_comp, hg]; exact hf
    refine ⟨h.lift g he, (h.lift_fac_assoc _ _ _).trans hg, fun a ha ↦
      h.unique he ?_ (h.lift_fac ..)⟩
    rw [← cancel_mono i, Category.assoc, hg]
    exact ha

lemma hasFinal_of_openCover (𝒰 : OpenCover.{u} X)
    (h : ∀ i, HasFinal (P := blowupProblem (I.comap (𝒰.f i))) ⊤) :
    HasFinal (P := blowupProblem I) ⊤ := by
  refine hasFinal _ (covers_openCover I 𝒰) fun i ↦ ?_
  obtain ⟨Y, p, hp⟩ := h i
  exact ⟨Y, _, final_overOpen _ ((isBlowup_iff _ _).mpr hp)⟩

end Blowup

open Blowup

namespace PrincipalCartier

open IsLocalRing

variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  {I K : Ideal R}

lemma not_le_maximal_mul (h : PrincipalCartier I) : ¬ I ≤ maximalIdeal R * I := by
  obtain ⟨a, ha, rfl⟩ := h
  intro hle
  obtain ⟨z, hz, e⟩ := Ideal.mem_mul_span_singleton.mp (hle (Ideal.mem_span_singleton_self a))
  have : z = 1 := (mul_cancel_right_mem_nonZeroDivisors ha).mp (e.trans (one_mul a).symm)
  subst z
  exact hz isUnit_one

lemma le_maximal_mul (h : PrincipalCartier I) (hle : K ≤ I) (hne : ¬ I ≤ K) :
    K ≤ maximalIdeal R * I := by
  obtain ⟨a, -, rfl⟩ := h
  intro x hx
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp (hle hx)
  refine Ideal.mem_mul_span_singleton.mpr ⟨b, fun (hb : IsUnit b) ↦ hne ?_, rfl⟩
  rw [Ideal.span_singleton_le_iff_mem]
  exact (K.unit_mul_mem_iff_mem hb).mp hx

lemma le_iff_map (h : PrincipalCartier I) (hle : K ≤ I)
    (φ : R →+* S) [IsLocalHom φ] (h' : PrincipalCartier (I.map φ)) :
    I ≤ K ↔ I.map φ ≤ K.map φ := by
  refine ⟨fun e ↦ Ideal.map_mono e, fun e ↦ ?_⟩
  by_contra hn
  have := e.trans (Ideal.map_mono (h.le_maximal_mul hle hn))
  rw [Ideal.map_mul] at this
  exact h'.not_le_maximal_mul (this.trans (Ideal.mul_mono_left (map_maximalIdeal_le φ)))

lemma le_of_iSup (h : PrincipalCartier I) {ι : Sort*} (J : ι → Ideal R)
    (e : iSup J = I) : ∃ i, I ≤ J i := by
  by_contra! hn
  exact h.not_le_maximal_mul (e.ge.trans (iSup_le fun i ↦
    h.le_maximal_mul ((le_iSup J i).trans e.le) (hn i)))

end PrincipalCartier

variable {K : X.IdealSheafData}

/-- Open condition on tests for `I` where the pullback is generated by `K`. -/
def chartCondition (hle : K ≤ I) : Condition (blowupProblem I) where
  atPoint f x := stalk (I.comap f) x ≤ stalk (K.comap f) x
  isOpen {_ f} h :=
    isOpen_iff_mem_nhds.mpr fun _ hx ↦
      (show IsCartier (I.comap f) from h).fg.eventually_stalk_le hx
  natural {_ _ f g} hf hg i e z := by
    have h₁ := (show IsCartier (I.comap f) from hf).principal (i z)
    have h₂ := (show IsCartier (I.comap g) from hg).principal z
    change stalk (I.comap f) (i z) ≤ stalk (K.comap f) (i z) ↔
      stalk (I.comap g) z ≤ stalk (K.comap g) z
    simp only [← e, comap_comp, stalk_comap (I.comap f) i, stalk_comap (K.comap f) i] at h₂ ⊢
    exact h₁.le_iff_map (stalk_mono (comap_mono _ hle) _) (i.stalkMap z).hom h₂

lemma exists_le_stalk_comap (f : Y ⟶ X) (hf : IsCartier (I.comap f))
    {ι : Sort*} (J : ι → X.IdealSheafData) (h : (⨆ i, J i) = I) (y : Y) :
    ∃ i, stalk (I.comap f) y ≤ stalk ((J i).comap f) y := by
  apply (hf.principal y).le_of_iSup (fun i ↦ stalk ((J i).comap f) y)
  have e : (⨆ i, (J i).comap f) = I.comap f := by
    rw [← h]
    exact (map_gc f).l_iSup.symm
  exact (stalk_iSup y (fun i ↦ (J i).comap f)).symm.trans (congrArg (stalk · y) e)

lemma covers_chartCondition {ι : Type u} (J : ι → X.IdealSheafData)
    (h : iSup J = I) :
    Covers (fun i ↦ chartCondition ((le_iSup J i).trans h.le)) :=
  fun _ f hf y ↦ exists_le_stalk_comap f hf J h y

namespace IsBlowup

/-- Chart open where the pullback is generated by a subideal. -/
def chart (h : IsBlowup I p) (hle : K ≤ I) : Y.Opens :=
  (chartCondition hle).locus h.final.good

lemma mem_chart (h : IsBlowup I p) (hle : K ≤ I) (y : Y) :
    y ∈ h.chart hle ↔ stalk (I.comap p) y ≤ stalk (K.comap p) y :=
  Iff.rfl

end IsBlowup

end AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData
