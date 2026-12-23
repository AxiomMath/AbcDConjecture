/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Blowup.Basic
public import AbcDConjecture.Transcendence.Geo.Blowup.Ring
public import AbcDConjecture.Transcendence.Geo.Ideal.Sp
public import AbcDConjecture.Transcendence.Deep.ProjectiveLine.Global

/-! # Construction of blowups

Existence and affine chart description, by gluing terminal charts. No
separatedness, Noetherian, or even finite generation hypotheses.

* `IsBlowup.chartSpec`: spectrum of a blowup ring maps openly to blowup.
* `IsBlowup.isAffineOpen_stdChart`: standard affine opens.
* `IdealSheafData.blowup`: a chosen model.
-/

@[expose] public section
noncomputable section

open AbcDConjecture _root_.AlgebraicGeometry CategoryTheory Filter Topology
open scoped nonZeroDivisors
open AbcDConjecture.Transcendence.TerminalAtlas

namespace AbcDConjecture.AlgebraicGeometry

universe u
variable {R B : Type u} [CommRing R] [CommRing B]
variable {X Y : Scheme.{u}}

namespace Scheme

lemma dvd_of_germ {U : X.Opens} (a b : Γ(X, U))
    (ha : ∀ x hx, (X.presheaf.germ U x hx).hom a ∈ (X.presheaf.stalk x)⁰)
    (hd : ∀ x hx, (X.presheaf.germ U x hx).hom a ∣ (X.presheaf.germ U x hx).hom b) : a ∣ b := by
  classical
  have ex : ∀ x, ∃ c, ∀ hx,
      (X.presheaf.germ U x hx).hom b = (X.presheaf.germ U x hx).hom a * c := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨c,h⟩ := hd x hx
      exact ⟨c,fun _ ↦ h⟩
    · exact ⟨0, fun h ↦ False.elim (hx h)⟩
  choose c hc using ex
  have hr : X.RegOn U c := by
    intro x hx
    obtain ⟨s,hs,h⟩ := X.exists_regAt (c x)
    have e (y) (hy : y ∈ U) : X.rawOf U b y = X.rawOf U a y * c y := by
      rw [X.rawOf_apply b hy, X.rawOf_apply a hy, hc y hy]
    refine hs.congr ?_
    have he := (X.regOn_rawOf U b x hx).eventuallyEq
      ((X.regOn_rawOf U a x hx).mul hs) (by rw [Pi.mul_apply,h,e x hx])
    filter_upwards [he, U.isOpen.mem_nhds hx] with y h' hy
    rw [e y hy, Pi.mul_apply, X.rawOf_apply a hy] at h'
    exact (mul_cancel_left_mem_nonZeroDivisors (ha y hy)).mp h'.symm
  exact ⟨hr.sectionOf, TopCat.Presheaf.section_ext X.sheaf _ _ _ fun x hx ↦ by
    change (X.presheaf.germ U x hx).hom b = (X.presheaf.germ U x hx).hom (a * hr.sectionOf)
    rw [map_mul, hr.germ_sectionOf]; exact hc x hx⟩

end Scheme

open Scheme Scheme.IdealSheafData _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.IdealSheafData

namespace Sp

lemma ideal_top_global (I : Ideal R) :
    (ideal I).ideal ⟨⊤, isAffineOpen_top _⟩ = I.map (ΓSpecIso (CommRingCat.of R)).inv.hom := by
  rw [ideal_eq]
  exact (equivOfIsAffine.apply_symm_apply (I.comap (ΓSpecIso (CommRingCat.of R)).hom.hom)).trans
    (Ideal.map_comap_of_equiv (ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.symm).symm

lemma stalk_comap_ideal (I : Ideal R) (f : X ⟶ Sp R) (x : X) :
    ((ideal I).comap f).stalk x = I.map ((X.presheaf.germ ⊤ x trivial).hom.comp (adj f)) := by
  rw [stalk_comap, ← (ideal I).map_germOs_ideal ⟨⊤, isAffineOpen_top _⟩ _ trivial,
    ideal_top_global, Ideal.map_map, Ideal.map_map]
  refine congrArg (fun φ : R →+* X.presheaf.stalk x ↦ I.map φ) (RingHom.ext fun r ↦ ?_)
  exact f.germ_stalkMap_apply ⊤ x trivial ((ΓSpecIso (CommRingCat.of R)).inv r)

lemma isCartier_ideal (I : Ideal R) (h : PrincipalCartier I) : (ideal I).IsCartier := by
  rw [isCartier_iff]
  intro x
  refine ⟨⟨⊤, isAffineOpen_top _⟩,trivial,?_⟩
  rw [ideal_top_global]
  exact h.map _ <| RingHom.Flat.of_bijective
    (ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.symm.bijective

lemma ideal_span_le {I : Ideal R} {a : R} (ha : a ∈ I) :
    ideal (Ideal.span {a}) ≤ ideal I :=
  ideal_le_ideal.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))

end Sp

namespace IsBlowupRing
variable {I : Ideal R} {a : R} {φ : R →+* B}

lemma final (h : IsBlowupRing I a φ) :
    Final (chartCondition (Sp.ideal_span_le h.mem)) (Sp.map φ) where
  good := by
    change ((Sp.ideal I).comap (Sp.map φ)).IsCartier
    rw [Sp.comap_ideal]
    exact Sp.isCartier_ideal _ ⟨_,h.regular,h.map_ideal⟩
  holds y := by
    change ((Sp.ideal I).comap (Sp.map φ)).stalk y ≤
      ((Sp.ideal (Ideal.span {a})).comap (Sp.map φ)).stalk y
    rw [Sp.comap_ideal, Sp.comap_ideal, h.map_ideal, Ideal.map_span, Set.image_singleton]
  lift {X} f hf hc := by
    let ψ := Sp.adj f
    have he (x : X) : ((Sp.ideal I).comap f).stalk x ≤
        Ideal.span {(X.presheaf.germ ⊤ x trivial).hom (ψ a)} := by
      refine (show _ ≤ ((Sp.ideal (Ideal.span {a})).comap f).stalk x from hc x).trans ?_
      rw [Sp.stalk_comap_ideal, Ideal.map_span, Set.image_singleton]
      exact le_rfl
    have hr (x : X) (_ : x ∈ (⊤ : X.Opens)) :
        (X.presheaf.germ ⊤ x trivial).hom (ψ a) ∈ (X.presheaf.stalk x)⁰ :=
      ((show ((Sp.ideal I).comap f).IsCartier from hf).principal x).of_le_span (he x)
    have hd : ∀ b ∈ I, ψ a ∣ ψ b := by
      intro b hb
      refine dvd_of_germ _ _ hr fun x _ ↦ Ideal.mem_span_singleton.mp (he x ?_)
      rw [Sp.stalk_comap_ideal]
      exact Ideal.mem_map_of_mem ((X.presheaf.germ ⊤ x trivial).hom.comp ψ) hb
    have hreg := nonZeroDivisors_of_germOs (ψ a) hr
    obtain ⟨l,hl⟩ := h.exists_map ψ hreg hd
    obtain ⟨g,rfl⟩ := Sp.adj.surjective l
    have w (k : X ⟶ Sp B) : (Sp.adj k).comp φ = Sp.adj (k ≫ Sp.map φ) :=
      RingHom.ext fun r ↦ (Sp.adj_comp_map k φ r).symm
    exact ⟨g,Sp.adj.injective ((w g).symm.trans hl),fun k hk ↦
      Sp.adj.injective (h.unique hreg ((w k).trans (congrArg Sp.adj hk)) hl)⟩

end IsBlowupRing

namespace Scheme.IdealSheafData

namespace Blowup

lemma iSup_sp_ideal {ι : Type*} (s : ι → R) {I : Ideal R}
    (h : Ideal.span (Set.range s) = I) :
    (⨆ i, Sp.ideal (Ideal.span {s i})) = Sp.ideal I := by
  rw [← h, Ideal.span_range_eq_iSup]
  exact (Sp.ideal.toOrderIso.map_iSup (fun i ↦ Ideal.span {s i})).symm

lemma hasFinal_sp (K : (Sp R).IdealSheafData) :
    HasFinal (P := K.blowupProblem) ⊤ := by
  obtain ⟨I,rfl⟩ := Sp.ideal_surjective K
  have h : Ideal.span (Set.range fun i : I ↦ i.1) = I := by simp
  refine hasFinal _ (covers_chartCondition _ (iSup_sp_ideal _ h)) fun a ↦ ?_
  obtain ⟨B,_,φ,hφ⟩ := IsBlowupRing.existence I a.1 a.2
  exact ⟨_,_,hφ.final⟩

end Blowup

theorem exists_isBlowup (I : X.IdealSheafData) : ∃ (Y : Scheme.{u}) (p : Y ⟶ X),
    I.IsBlowup p := by
  obtain ⟨Y,p,h⟩ := Blowup.hasFinal_of_openCover (I := I) X.affineCover
    (fun i ↦ Blowup.hasFinal_sp (R := X.affineOpenCover.X i) _)
  exact ⟨Y,p,(isBlowup_iff ..).mpr h⟩

/-- A chosen model of the blowup. -/
def blowup (I : X.IdealSheafData) : Scheme.{u} :=
  I.exists_isBlowup.choose

/-- Projection map. -/
def π (I : X.IdealSheafData) : I.blowup ⟶ X :=
  I.exists_isBlowup.choose_spec.choose

namespace IsBlowup

section sp

variable {I : Ideal R} {p : Y ⟶ Sp R} (h : (Sp.ideal I).IsBlowup p)

/-- The `a` chart on the blowup. -/
def stdChart (a : R) (ha : a ∈ I) : Y.Opens :=
  h.chart (Sp.ideal_span_le ha)

variable {a : R} {φ : R →+* B}

/-- Spectrum of the `a` blowup ring maps into the blowup. -/
def chartSpec (hφ : IsBlowupRing I a φ) : Sp B ⟶ Y :=
  h.lift (Sp.map φ) hφ.final.good

@[reassoc (attr := simp)]
lemma chartSpec_fac (hφ : IsBlowupRing I a φ) :
    h.chartSpec hφ ≫ p = Sp.map φ :=
  h.lift_fac ..

instance (hφ : IsBlowupRing I a φ) : IsOpenImmersion (h.chartSpec hφ) :=
  (h.final.inclusion hφ.final le_top _ (h.chartSpec_fac hφ)).1

lemma range_chartSpec (hφ : IsBlowupRing I a φ) :
    Set.range (h.chartSpec hφ) = h.stdChart a hφ.mem :=
  Set.ext (h.final.inclusion hφ.final le_top _ (h.chartSpec_fac hφ)).2

lemma isAffineOpen_stdChart (a : R) (ha : a ∈ I) :
    IsAffineOpen (h.stdChart a ha) := by
  obtain ⟨S,_,ψ,hψ⟩ := IsBlowupRing.existence I a ha
  have e : h.stdChart a ha = h.chartSpec hψ ''ᵁ ⊤ :=
    TopologicalSpace.Opens.ext ((h.range_chartSpec hψ).symm.trans (Set.image_univ).symm)
  rw [e]
  exact (isAffineOpen_top _).image_of_isOpenImmersion _

end sp

end IsBlowup

end Scheme.IdealSheafData

end AbcDConjecture.AlgebraicGeometry
