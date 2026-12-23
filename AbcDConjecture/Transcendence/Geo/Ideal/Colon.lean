/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Ideal.FG
public import Mathlib.RingTheory.Ideal.Colon

/-! # Ideal quotients -/

@[expose] public noncomputable section

open CategoryTheory
open scoped nonZeroDivisors

namespace AbcDConjecture.Ideal

open _root_.Ideal

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Colon with denominator an ideal. -/
def quotBy (I J : Ideal R) : Ideal R := I.colon J

variable {I J K : Ideal R}

lemma mem_quotBy {a : R} : a ∈ quotBy I J ↔ ∀ b ∈ J, a * b ∈ I :=
  Submodule.mem_colon

lemma mem_quotBy_span_singleton {a b : R} :
    a ∈ quotBy I (span {b}) ↔ a * b ∈ I :=
  mem_colon_span_singleton

lemma le_quotBy_iff : K ≤ quotBy I J ↔ K * J ≤ I :=
  ⟨fun h ↦ mul_le.mpr fun _ ha _ hb ↦ mem_quotBy.mp (h ha) _ hb,
   fun h _ ha ↦ mem_quotBy.mpr fun _ hb ↦ h (mul_mem_mul ha hb)⟩

variable (I J K)

lemma quotBy_sup : quotBy I (J ⊔ K) = quotBy I J ⊓ quotBy I K :=
  eq_of_forall_le_iff fun _ ↦ by rw [le_quotBy_iff, _root_.Ideal.mul_sup, sup_le_iff,
    le_inf_iff, le_quotBy_iff, le_quotBy_iff]

lemma bot_quotBy_span_eq_bot (x : R) :
    quotBy (⊥ : Ideal R) (span {x}) = ⊥ ↔ x ∈ R⁰ := by
  rw [← le_bot_iff, mem_nonZeroDivisors_iff_right]
  exact ⟨fun h _ e ↦ h (mem_quotBy_span_singleton.mpr e),
    fun h _ e ↦ h _ (mem_quotBy_span_singleton.mp e)⟩

lemma map_quotBy_localization (M : Submonoid R) (A : Type*) [CommRing A]
    [Algebra R A] [IsLocalization M A] (I : Ideal R) {J : Ideal R} (hJ : J.FG) :
    (quotBy I J).map (algebraMap R A) =
      quotBy (I.map (algebraMap R A)) (J.map (algebraMap R A)) := by
  induction J, hJ using Submodule.fg_induction with
  | singleton x =>
    change (quotBy I (span {x})).map _ = (quotBy (I.map _) ((span {x}).map _))
    rw [Ideal.map_span, Set.image_singleton]
    apply (Function.LeftInverse.injective (IsLocalization.map_under M A))
    ext y
    rw [mem_under, mem_under, mem_quotBy_span_singleton, ← map_mul,
      IsLocalization.algebraMap_mem_map_algebraMap_iff M,
      IsLocalization.algebraMap_mem_map_algebraMap_iff M]
    simp only [mem_quotBy_span_singleton, mul_assoc]
  | sup J₁ J₂ _ _ ih₁ ih₂ =>
    rw [Ideal.map_sup, quotBy_sup, quotBy_sup, IsLocalization.map_inf M, ih₁, ih₂]

end AbcDConjecture.Ideal

open _root_.AlgebraicGeometry

namespace AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData

open _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.IdealSheafData
  AbcDConjecture.AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}} {x : X}

lemma Represents.quotBy {I J : IdealFamily X} {U : X.Opens} (hU : IsAffineOpen U)
    {A B : Ideal Γ(X, U)} (h : Represents I A) (h' : Represents J B) (hB : B.FG) :
    Represents (fun y ↦ AbcDConjecture.Ideal.quotBy (I y) (J y))
      (AbcDConjecture.Ideal.quotBy A B) := by
  intro y hy
  dsimp only
  rw [← h y hy, ← h' y hy]
  let := (X.presheaf.germ U y hy).hom.toAlgebra
  have : IsLocalization (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl (X.presheaf.stalk y) :=
    hU.isLocalization_stalk ⟨y, hy⟩
  exact AbcDConjecture.Ideal.map_quotBy_localization
    (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl _ A hB

lemma QCAt.quotBy {I J : IdealFamily X} (h : QCAt x I) (h' : FGAt x J) :
    QCAt x (fun y ↦ AbcDConjecture.Ideal.quotBy (I y) (J y)) := by
  obtain ⟨U, hx, A, hA⟩ := h
  obtain ⟨V, hv, hv', B, hB, hr⟩ := h'.exists_affine_nhds (U.isOpen.eventually_mem hx)
  exact ⟨V, hv, _, (hA.res (homOfLE (fun y ↦ hv' y))).quotBy V.2 hr hB⟩

lemma FGAt.quotBy {I J : IdealFamily X} [IsLocallyNoetherian X]
    (h : FGAt x I) (h' : FGAt x J) :
    FGAt x (fun y ↦ AbcDConjecture.Ideal.quotBy (I y) (J y)) :=
  (h.qcAt.quotBy h').fgAt

/-- Ideal quotient (in quasi-coherent ideals); agrees stalkwise when the denominator is FG. -/
def quotBy (I J : X.IdealSheafData) : X.IdealSheafData :=
  ⨆ K : {K // K * J ≤ I}, K.val

variable {I J K : X.IdealSheafData}

lemma stalk_quotBy_le (x : X) :
    stalk (quotBy I J) x ≤ AbcDConjecture.Ideal.quotBy (stalk I x) (stalk J x) := by
  rw [quotBy, stalk_iSup]
  exact iSup_le fun K ↦ AbcDConjecture.Ideal.le_quotBy_iff.mpr
    (by rw [← stalk_mul]; exact stalk_mono K.property x)

lemma le_quotBy_iff_stalk :
    K ≤ quotBy I J ↔ ∀ x, stalk K x ≤ AbcDConjecture.Ideal.quotBy (stalk I x) (stalk J x) := by
  refine ⟨fun h x ↦ (stalk_mono h x).trans (stalk_quotBy_le x), fun h ↦ ?_⟩
  have : K * J ≤ I := by
    simpa only [le_iff_stalk, stalk_mul, ← AbcDConjecture.Ideal.le_quotBy_iff] using h
  exact le_iSup (fun K : {K // K * J ≤ I} ↦ K.val) ⟨K, this⟩

lemma le_quotBy_iff : K ≤ quotBy I J ↔ K * J ≤ I := by
  rw [le_quotBy_iff_stalk, le_iff_stalk]
  simp only [AbcDConjecture.Ideal.le_quotBy_iff, stalk_mul]

lemma quotBy_mul_le : quotBy I J * J ≤ I :=
  le_quotBy_iff.mp le_rfl

lemma stalk_quotBy (I : X.IdealSheafData) (h : FG J) (x : X) :
    stalk (quotBy I J) x = AbcDConjecture.Ideal.quotBy (stalk I x) (stalk J x) := by
  have hh y := (qcAt_stalk I y).quotBy (h.fgAt y)
  have le : ofStalk _ hh ≤ quotBy I J := by rw [le_quotBy_iff_stalk, stalk_ofStalk]; intro; rfl
  have := stalk_mono le x
  rw [stalk_ofStalk] at this
  exact le_antisymm (stalk_quotBy_le x) this

lemma comap_quotBy_le {Y : Scheme.{u}} (I J : X.IdealSheafData) (f : Y ⟶ X) :
    (quotBy I J).comap f ≤ quotBy (I.comap f) (J.comap f) := by
  rw [le_quotBy_iff, ← comap_mul]
  exact comap_mono f quotBy_mul_le

lemma IsCartier.bot_quotBy (h : IsCartier I) : quotBy (⊥ : X.IdealSheafData) I = ⊥ :=
  ext_stalk fun x ↦ by
    obtain ⟨a, ha, e⟩ := h.exists_stalk x
    rw [stalk_quotBy _ h.fg, e, stalk_bot, AbcDConjecture.Ideal.bot_quotBy_span_eq_bot]
    exact ha

lemma isCartier_of_bot_quotBy (hf : FG I) (h : quotBy (⊥ : X.IdealSheafData) I = ⊥)
    (he : ∀ x, ∃ a, stalk I x = Ideal.span {a}) : IsCartier I where
  fg := hf
  exists_stalk x := by
    obtain ⟨a, e⟩ := he x
    refine ⟨a, ?_, e⟩
    have := congrArg (stalk · x) h
    change stalk _ x = _ at this
    rwa [stalk_quotBy _ hf, stalk_bot, e, AbcDConjecture.Ideal.bot_quotBy_span_eq_bot] at this

lemma isCartier_of_comap {Y : Scheme.{u}} (f : Y ⟶ X) (hd : f.ker = ⊥)
    (hc : IsCartier (I.comap f)) (hf : FG I)
    (he : ∀ x, ∃ a, stalk I x = Ideal.span {a}) : IsCartier I := by
  refine isCartier_of_bot_quotBy hf ?_ he
  have := comap_quotBy_le ⊥ I f
  rwa [comap_bot, hc.bot_quotBy, le_bot_iff, comap_eq_bot_iff, hd, le_bot_iff] at this

end AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData
