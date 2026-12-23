/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.Algebra.Category.Ring.Instances
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Geometry.RingedSpace.Stalks
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Defs
import Mathlib.Topology.Sheaves.Stalks

/-! # Maps between projective spectra multiplying the degree -/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Threshold.BinaryCurve

noncomputable section

section ScaledProj

open HomogeneousLocalization TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj

variable {A B σ τ : Type} [CommRing A] [CommRing B]
  [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  {a : ℕ} (f : A →+* B) (hf : ∀ {d x}, x ∈ 𝒜 d → f x ∈ ℬ (a * d))

include hf in
private theorem scaled_proj_component (ha : 0 < a) (i : ℕ) (x : A) :
    GradedRing.proj ℬ (a * i) (f x) = f (GradedRing.proj 𝒜 i x) := by
  obtain ⟨y, rfl⟩ := (DirectSum.decompose 𝒜).symm.surjective x
  induction y using DirectSum.induction_on with
  | zero => simp
  | add p q hp hq =>
      simp only [DirectSum.decompose_symm_add, map_add, hp, hq]
  | of j y =>
      rw [DirectSum.decompose_symm_of]
      by_cases h : j = i
      · subst j
        simp only [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ (hf y.property),
          DirectSum.decompose_of_mem_same _ y.property]
      · have hh : a * j ≠ a * i := fun e => h (Nat.eq_of_mul_eq_mul_left ha e)
        simp only [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne _ (hf y.property) hh,
          DirectSum.decompose_of_mem_ne _ y.property h, map_zero]

/-- Every point of the source avoids the image of some positive-degree form. -/
@[expose] public def ScaledCover : Prop :=
  ∀ p : ProjectiveSpectrum ℬ, ∃ d, 0 < d ∧ ∃ x ∈ 𝒜 d, f x ∉ p.asHomogeneousIdeal

include hf in
/-- Contraction of homogeneous prime ideals for a positive degree-scaling map. -/
@[expose] public def scaledPoint (ha : 0 < a) (hc : ScaledCover (𝒜 := 𝒜) (ℬ := ℬ) f)
    (p : ProjectiveSpectrum ℬ) : ProjectiveSpectrum 𝒜 where
  asHomogeneousIdeal := ⟨p.asHomogeneousIdeal.toIdeal.comap f, fun i x hx => by
    change f (GradedRing.proj 𝒜 i x) ∈ p.asHomogeneousIdeal.toIdeal
    rw [← scaled_proj_component f hf ha]
    exact p.asHomogeneousIdeal.isHomogeneous (a * i) hx⟩
  isPrime := p.isPrime.comap f
  not_irrelevant_le h := by
    obtain ⟨d, hd, x, hx, hp⟩ := hc p
    exact hp (h (HomogeneousIdeal.mem_irrelevant_of_mem _ hd hx))

/-- Contraction of homogeneous primes as a continuous map. -/
@[expose] public def scaledContinuous (ha : 0 < a) (hc : ScaledCover (𝒜 := 𝒜) (ℬ := ℬ) f) :
    C(ProjectiveSpectrum ℬ, ProjectiveSpectrum 𝒜) where
  toFun := scaledPoint f hf ha hc
  continuous_toFun := by
    simp_rw [continuous_iff_isClosed, ProjectiveSpectrum.isClosed_iff_zeroLocus,
      exists_imp, forall_eq_apply_imp_iff]
    exact fun s => ⟨f '' s, by
      ext p
      simp only [ProjectiveSpectrum.mem_zeroLocus, Set.image_subset_iff]
      rfl⟩

variable {P : Submonoid A} {Q : Submonoid B}

/-- Mapping a homogeneous fraction scales the common degree of its numerator and denominator. -/
@[expose] public def scaledFraction (hPQ : P ≤ Q.comap f) (c : NumDenSameDeg 𝒜 P) :
    NumDenSameDeg ℬ Q :=
  ⟨a * c.deg, ⟨_, hf c.num.property⟩, ⟨_, hf c.den.property⟩, hPQ c.den_mem⟩

/-- The map on homogeneous localizations induced by a degree-scaling ring map. -/
@[expose] public def scaledLocalization (hPQ : P ≤ Q.comap f) :
    HomogeneousLocalization 𝒜 P →+* HomogeneousLocalization ℬ Q where
  toFun := Quotient.map' (scaledFraction f hf hPQ)
    fun x y (e : x.embedding = y.embedding) => by
      apply_fun IsLocalization.map (Localization Q) f hPQ at e
      change (scaledFraction f hf hPQ x).embedding = (scaledFraction f hf hPQ y).embedding
      simpa only [NumDenSameDeg.embedding, Localization.mk_eq_mk', IsLocalization.map_mk',
        scaledFraction] using e
  map_add' := Quotient.ind₂' fun x y => by
    apply val_injective
    simp only [← mk_add, Quotient.map'_mk'', val_mk, NumDenSameDeg.num_add,
      NumDenSameDeg.den_add, scaledFraction, map_add, map_mul]
  map_mul' := Quotient.ind₂' fun x y => by
    apply val_injective
    simp only [← mk_mul, Quotient.map'_mk'', val_mk, NumDenSameDeg.num_mul,
      NumDenSameDeg.den_mul, scaledFraction, map_mul]
  map_zero' := by
    apply val_injective
    simp only [← mk_zero (𝒜 := 𝒜), Quotient.map'_mk'', val_mk, scaledFraction,
      NumDenSameDeg.num_zero, ZeroMemClass.coe_zero, map_zero, NumDenSameDeg.den_zero, map_one]
    rfl
  map_one' := by
    apply val_injective
    simp only [← mk_one (𝒜 := 𝒜), Quotient.map'_mk'', val_mk, scaledFraction,
      NumDenSameDeg.num_one, NumDenSameDeg.den_one, map_one]
    rfl

private theorem scaledLocalization_mk (hPQ : P ≤ Q.comap f) (c : NumDenSameDeg 𝒜 P) :
    scaledLocalization f hf hPQ (mk c) = mk (scaledFraction f hf hPQ c) := rfl

variable (ha : 0 < a) (hc : ScaledCover (𝒜 := 𝒜) (ℬ := ℬ) f)

/-- The induced ring map on degree-zero localizations at the contracted prime and the prime. -/
@[expose] public def scaledLocal (p : ProjectiveSpectrum ℬ) :
    AtPrime 𝒜 (scaledPoint f hf ha hc p).asHomogeneousIdeal.toIdeal →+*
      AtPrime ℬ p.asHomogeneousIdeal.toIdeal :=
  scaledLocalization f hf le_rfl

private theorem scaledLocal_isLocal (p : ProjectiveSpectrum ℬ) :
    IsLocalHom (scaledLocal f hf ha hc p) where
  map_nonunit x hx := by
    rw [← isUnit_iff_isUnit_val] at hx ⊢
    have he : (scaledLocal f hf ha hc p x).val = Localization.localRingHom
        (scaledPoint f hf ha hc p).asHomogeneousIdeal.toIdeal
        p.asHomogeneousIdeal.toIdeal f rfl x.val := by
      obtain ⟨⟨i, n, d, hd⟩, rfl⟩ := x.mk_surjective
      change Localization.mk (f n) ⟨f d, hd⟩ =
        Localization.localRingHom _ _ f rfl (Localization.mk n ⟨d, hd⟩)
      exact (Localization.localRingHom_mk
        (scaledPoint f hf ha hc p).asHomogeneousIdeal.toIdeal p.asHomogeneousIdeal.toIdeal
        f rfl n ⟨d, hd⟩).symm
    rw [he] at hx
    have := Localization.isLocalHom_localRingHom
      (scaledPoint f hf ha hc p).asHomogeneousIdeal.toIdeal p.asHomogeneousIdeal.toIdeal f rfl
    exact IsLocalHom.map_nonunit _ hx

open AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf in
/-- Pullback of sections by applying `scaledLocal` pointwise. -/
@[expose] public def scaledSections (U : Opens (ProjectiveSpectrum 𝒜)) :
    (structureSheaf 𝒜).obj.obj (.op U) →+*
      (structureSheaf ℬ).obj.obj (.op (U.comap (scaledContinuous f hf ha hc))) where
  toFun s := ⟨fun y => scaledLocal f hf ha hc y.1 (s.1 ⟨_, y.2⟩), by
    rintro ⟨p, hp⟩
    obtain ⟨W, hpW, hWU, i, b, c, hcW, he⟩ := s.2 ⟨_, hp⟩
    refine ⟨W.comap (scaledContinuous f hf ha hc), hpW,
      homOfLE (fun _ h => hWU.le h), a * i, ⟨_, hf b.property⟩, ⟨_, hf c.property⟩,
      fun y => hcW ⟨_, y.2⟩, fun y => ?_⟩
    change scaledLocal f hf ha hc y.1
      (s.1 (hWU ⟨scaledContinuous f hf ha hc y.1, y.2⟩)) = _
    exact (congrArg (scaledLocal f hf ha hc y.1) (he ⟨_, y.2⟩)).trans
      (scaledLocalization_mk f hf le_rfl _)⟩
  map_zero' := Subtype.ext (funext fun y => map_zero (scaledLocal f hf ha hc y.1))
  map_one' := Subtype.ext (funext fun y => map_one (scaledLocal f hf ha hc y.1))
  map_add' x y := Subtype.ext (funext fun z => map_add (scaledLocal f hf ha hc z.1) _ _)
  map_mul' x y := Subtype.ext (funext fun z => map_mul (scaledLocal f hf ha hc z.1) _ _)

/-- The map of sheafed spaces induced by the degree-scaling ring map. -/
@[expose] public def scaledSheafed : Proj.toSheafedSpace ℬ ⟶ Proj.toSheafedSpace 𝒜 where
  hom :=
    { base := TopCat.ofHom (scaledContinuous f hf ha hc)
      c :=
        { app := fun U => by
            let V : Opens (ProjectiveSpectrum 𝒜) := U.unop
            change (structureSheaf 𝒜).obj.obj (.op V) ⟶
              (structureSheaf ℬ).obj.obj (.op (V.comap (scaledContinuous f hf ha hc)))
            exact CommRingCat.ofHom (scaledSections f hf ha hc V) } }

/-- Under the homogeneous localization identifications, the stalk map is `scaledLocal`. -/
public theorem scaled_stalk (p : ProjectiveSpectrum ℬ) :
    (Proj.stalkIso 𝒜 (scaledPoint f hf ha hc p)).hom ≫
      CommRingCat.ofHom (scaledLocal f hf ha hc p) ≫ (Proj.stalkIso ℬ p).inv =
        (scaledSheafed f hf ha hc).hom.stalkMap p := by
  let q := scaledPoint f hf ha hc p
  let g := (scaledSheafed f hf ha hc).hom
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change (Proj.stalkIso' ℬ p).symm (scaledLocal f hf ha hc p (Proj.stalkIso' 𝒜 q x)) =
    (g.stalkMap p) x
  apply (Proj.stalkIso' ℬ p).injective
  rw [RingEquiv.apply_symm_apply]
  obtain ⟨U, hq, t, rfl⟩ := (structureSheaf 𝒜).presheaf.exists_germ_eq x
  have hg := PresheafedSpace.stalkMap_germ_apply g U p hq t
  have hg' := congrArg (Proj.stalkIso' ℬ p) hg
  have hA := Proj.stalkIso'_germ 𝒜 U q hq t
  have hB := Proj.stalkIso'_germ ℬ (U.comap (scaledContinuous f hf ha hc)) p hq
    (scaledSections f hf ha hc U t)
  exact (congrArg (scaledLocal f hf ha hc p) hA).trans (hB.symm.trans hg'.symm)

/-- A ring substitution multiplying degrees by a positive integer induces a map on `Proj`,
provided the images of positive-degree forms have no common zero on the source. -/
@[expose] public def scaledProj : Proj ℬ ⟶ Proj 𝒜 where
  __ := (scaledSheafed f hf ha hc).hom
  prop p := by
    let p' : ProjectiveSpectrum ℬ := p
    let q := scaledPoint f hf ha hc p'
    let g := (scaledSheafed f hf ha hc).hom
    change IsLocalHom (g.stalkMap p').hom
    have he := congrArg CommRingCat.Hom.hom (scaled_stalk f hf ha hc p')
    change ((Proj.stalkIso' ℬ p').symm.toRingHom.comp (scaledLocal f hf ha hc p')).comp
      (Proj.stalkIso' 𝒜 q).toRingHom = (g.stalkMap p').hom at he
    have hA : IsLocalHom (Proj.stalkIso' 𝒜 q).toRingHom :=
      isLocalHom_of_iso (Proj.stalkIso' 𝒜 q).toCommRingCatIso
    have hB : IsLocalHom (Proj.stalkIso' ℬ p').symm.toRingHom :=
      isLocalHom_of_iso (Proj.stalkIso' ℬ p').toCommRingCatIso.symm
    have hlocal := scaledLocal_isLocal f hf ha hc p'
    rw [← he]
    exact ⟨fun x hx => hA.map_nonunit x (hlocal.map_nonunit _ (hB.map_nonunit _ hx))⟩

private theorem scaled_preimage_basicOpen (s : A) :
    scaledProj f hf ha hc ⁻¹ᵁ Proj.basicOpen 𝒜 s = Proj.basicOpen ℬ (f s) := rfl

/-- The induced map of the degree-zero chart rings at `s` and `f s`. -/
@[expose] public def scaledAway (s : A) : Away 𝒜 s →+* Away ℬ (f s) :=
  scaledLocalization f hf (by rintro _ ⟨q, rfl⟩; exact ⟨q, by rw [map_pow]⟩)

/-- The map on chart rings sends `x / s^q` to `f x / (f s)^q`. -/
@[simp] public theorem scaledAway_mk {d : ℕ} {s : A} (hs : s ∈ 𝒜 d)
    (q : ℕ) (x : A) (hx : x ∈ 𝒜 (q • d)) :
    scaledAway f hf s (Away.mk 𝒜 hs q x hx) =
      Away.mk ℬ (hf hs) q (f x) (by simpa [Nat.mul_left_comm] using hf hx) := by
  apply val_injective
  change Localization.mk (f x) ⟨f (s ^ q), _⟩ = Localization.mk (f x) ⟨f s ^ q, _⟩
  congr 1
  exact Subtype.ext (map_pow f s q)

private theorem scaled_awayToSection {d : ℕ} {s : A} (hs : s ∈ 𝒜 d) :
    Proj.awayToSection 𝒜 s ≫
      (scaledProj (𝒜 := 𝒜) (ℬ := ℬ) f hf ha hc).appLE
        (Proj.basicOpen 𝒜 s) (Proj.basicOpen ℬ (f s))
        (scaled_preimage_basicOpen f hf ha hc s).ge =
    CommRingCat.ofHom (scaledAway (𝒜 := 𝒜) (ℬ := ℬ) f hf s) ≫ Proj.awayToSection ℬ (f s) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨q, x, hx, rfl⟩ := Away.mk_surjective 𝒜 hs z
  change scaledSections f hf ha hc (ProjectiveSpectrum.basicOpen 𝒜 s)
      (Proj.awayToSection 𝒜 s (Away.mk 𝒜 hs q x hx)) =
    Proj.awayToSection ℬ (f s) (scaledAway f hf s (Away.mk 𝒜 hs q x hx))
  rw [scaledAway_mk f hf hs]
  refine Subtype.ext (funext fun p => ?_)
  let t : ProjectiveSpectrum ℬ := p.1
  have hprime : t.asHomogeneousIdeal.toIdeal.IsPrime := t.isPrime
  apply (val_injective (𝒜 := ℬ) (x := t.asHomogeneousIdeal.toIdeal.primeCompl))
  change Localization.mk (f x) ⟨f (s ^ q), _⟩ = Localization.mk (f x) ⟨f s ^ q, _⟩
  congr 1
  exact Subtype.ext (map_pow f s q)

/-- On an affine chart the projective map is induced by the localized ring map. -/
public theorem scaled_awayι {d : ℕ} {s : A} (hs : s ∈ 𝒜 d) (hd : 0 < d) :
    Proj.awayι ℬ (f s) (hf hs) (Nat.mul_pos ha hd) ≫ scaledProj (𝒜 := 𝒜) (ℬ := ℬ) f hf ha hc =
      Spec.map (CommRingCat.ofHom (scaledAway (𝒜 := 𝒜) (ℬ := ℬ) f hf s)) ≫
        Proj.awayι 𝒜 s hs hd := by
  have hle : Proj.basicOpen ℬ (f s) ≤
      scaledProj (𝒜 := 𝒜) (ℬ := ℬ) f hf ha hc ⁻¹ᵁ Proj.basicOpen 𝒜 s :=
    (scaled_preimage_basicOpen (𝒜 := 𝒜) (ℬ := ℬ) f hf ha hc s).ge
  have hi := ((scaledProj f hf ha hc).resLE_comp_ι hle).symm
  rw [Proj.awayι, Proj.awayι, Category.assoc, hi, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  apply ext_to_Spec
  have hA := Proj.basicOpenToSpec_app_top 𝒜 s
  change (Proj.basicOpenToSpec 𝒜 s).appTop = _ at hA
  have hB := Proj.basicOpenToSpec_app_top ℬ (f s)
  change (Proj.basicOpenToSpec ℬ (f s)).appTop = _ at hB
  have hR := (scaledProj f hf ha hc).resLE_app_top hle
  change ((scaledProj f hf ha hc).resLE _ _ hle).appTop = _ at hR
  simp only [Scheme.Γ_map_op, Scheme.Hom.comp_appTop, Proj.basicOpenIsoSpec_hom, hA, hB, hR,
    Category.assoc, Scheme.ΓSpecIso_naturality_assoc, Iso.inv_hom_id_assoc]
  have h := congrArg (fun g => g ≫ (Proj.basicOpen ℬ (f s)).topIso.inv)
    (scaled_awayToSection (𝒜 := 𝒜) (ℬ := ℬ) f hf ha hc hs)
  simp only [Category.assoc] at h
  let e := Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 s))
  exact congrArg (fun k => e.inv ≫ e.hom ≫ k) h

end ScaledProj

end

end AbcDConjecture.Threshold.BinaryCurve
