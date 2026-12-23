/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
public import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-! # Gluing a graded map on standard projective charts

A graded ring map induces a morphism of projective spectra when the basic opens of the
images of the chosen positive-degree elements cover `Proj` of the target graded ring.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization

noncomputable section

namespace AbcDConjecture.Remarks.Fermat

universe u v

section GradedProjection

variable {A B σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (f : 𝒜 →+*ᵍ ℬ)

private theorem awayMap_map_comm {d e : ℕ} {s t : A} (hs : s ∈ 𝒜 d) (ht : t ∈ 𝒜 e)
    {r : A} (hr : r = s * t) :
    (awayMap ℬ (f.map_mem ht) (f.congr_arg hr |>.trans (f.map_mul s t))).comp (Away.map f s) =
      (Away.map f r).comp (awayMap 𝒜 ht hr) := by
  ext x : 1
  obtain ⟨m, x, hx, rfl⟩ := Away.mk_surjective 𝒜 hs x
  simp only [RingHom.comp_apply, Away.map_mk, awayMap_mk, map_mul, map_pow,
    GradedRingHom.coe_toRingHom]

private theorem chart_projection_overlap {d e : ℕ} {s t : A} (hs : s ∈ 𝒜 d) (ht : t ∈ 𝒜 e)
    (hd : 0 < d) (he : 0 < e) :
    pullback.fst (Proj.awayι ℬ (f s) (f.map_mem hs) hd) (Proj.awayι ℬ (f t) (f.map_mem ht) he) ≫
        Spec.map (CommRingCat.ofHom (Away.map f s)) ≫ Proj.awayι 𝒜 s hs hd =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (Away.map f t)) ≫ Proj.awayι 𝒜 t ht he := by
  let e := Proj.pullbackAwayιIso ℬ (f.map_mem hs) hd (f.map_mem ht) he (f.map_mul s t)
  rw [← cancel_epi e.inv]
  dsimp only [e]
  erw [Proj.pullbackAwayιIso_inv_fst_assoc ℬ (f.map_mem hs) hd (f.map_mem ht) he (f.map_mul s t),
    Proj.pullbackAwayιIso_inv_snd_assoc ℬ (f.map_mem hs) hd (f.map_mem ht) he (f.map_mul s t)]
  simp only [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    awayMap_map_comm f hs ht rfl, awayMap_map_comm f ht hs (mul_comm s t)]
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Proj.SpecMap_awayMap_awayι,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Proj.SpecMap_awayMap_awayι]
  congr 1

variable {ι : Type v} (s : ι → A) {d : ι → ℕ} (hs : ∀ i, s i ∈ 𝒜 (d i))
  (hd : ∀ i, 0 < d i) (hCover : (⨆ i, Proj.basicOpen ℬ (f (s i))) = ⊤)

/-- The affine cover of `Proj ℬ` by the standard charts of the images of `s`. -/
@[expose] def gradedImageCover : (Proj ℬ).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) ι
    (fun i ↦ Spec (.of (Away ℬ (f (s i)))))
    (fun i ↦ Proj.awayι ℬ (f (s i)) (f.map_mem (hs i)) (hd i)) (by
      intro x
      have hx : x ∈ ⨆ i, Proj.basicOpen ℬ (f (s i)) := by rw [hCover]; trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      have he := Proj.opensRange_awayι ℬ (f (s i)) (f.map_mem (hs i)) (hd i)
      obtain ⟨y, hy⟩ := he.symm ▸ hi
      exact ⟨i, y, hy⟩)
    (fun _ ↦ inferInstance)

/-- A graded map induces a projective morphism when the images of the indicated standard
charts cover the source. -/
def gradedMapOfCover : Proj ℬ ⟶ Proj 𝒜 :=
  (gradedImageCover f s hs hd hCover).glueMorphisms
    (fun i ↦ Spec.map (CommRingCat.ofHom (Away.map f (s i))) ≫ Proj.awayι 𝒜 (s i) (hs i) (hd i))
    (fun i j ↦ chart_projection_overlap f (hs i) (hs j) (hd i) (hd j))

/-- On a chart the glued projective morphism is induced by the degree-zero localization map. -/
@[reassoc] theorem awayι_comp_gradedMapOfCover (i : ι) :
    Proj.awayι ℬ (f (s i)) (f.map_mem (hs i)) (hd i) ≫ gradedMapOfCover f s hs hd hCover =
      Spec.map (CommRingCat.ofHom (Away.map f (s i))) ≫ Proj.awayι 𝒜 (s i) (hs i) (hd i) :=
  (gradedImageCover f s hs hd hCover).ι_glueMorphisms _ _ i

end GradedProjection

section Points

variable {A B σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

private theorem awayι_mem_iff {s : A} (hs : s ∈ 𝒜 1) (z : Spec (.of (Away 𝒜 s)))
    {d : ℕ} {p : A} (hp : p ∈ 𝒜 d) :
    p ∈ (show ProjectiveSpectrum 𝒜 from Proj.awayι 𝒜 s hs Nat.one_pos z).asHomogeneousIdeal ↔
      Away.mk 𝒜 hs d p (by simpa using hp) ∈ (show PrimeSpectrum (Away 𝒜 s) from z).asIdeal := by
  let e := Proj.basicOpenIsoSpec 𝒜 s hs Nat.one_pos
  have he : e.hom (e.inv z) = z := congrArg (fun m : Spec (.of (Away 𝒜 s)) ⟶ _ ↦ m z) e.inv_hom_id
  have hm : Away.mk 𝒜 hs d p (by simpa using hp) ∈
      (show PrimeSpectrum (Away 𝒜 s) from e.hom (e.inv z)).asIdeal ↔
      p ∈ (show ProjectiveSpectrum 𝒜 from (e.inv z).val).asHomogeneousIdeal :=
    ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply 𝒜 (e.inv z) _
  rw [he] at hm
  exact hm.symm

/-- The map glued from degree-one charts contracts the homogeneous prime ideals by `f`. -/
theorem gradedMapOfCover_asHomogeneousIdeal {ι : Type v} (f : 𝒜 →+*ᵍ ℬ)
    (s : ι → A) (hs : ∀ i, s i ∈ 𝒜 1) (hCover : (⨆ i, Proj.basicOpen ℬ (f (s i))) = ⊤)
    (x : Proj ℬ) :
    (show ProjectiveSpectrum 𝒜 from
      gradedMapOfCover f s hs (fun _ ↦ Nat.one_pos) hCover x).asHomogeneousIdeal =
        HomogeneousIdeal.comap f (show ProjectiveSpectrum ℬ from x).asHomogeneousIdeal := by
  let cov := gradedImageCover f s hs (fun _ ↦ Nat.one_pos) hCover
  let i : ι := cov.idx x
  obtain ⟨z, hz⟩ := cov.covers x
  change Spec (.of (Away ℬ (f (s i)))) at z
  change Proj.awayι ℬ (f (s i)) (f.map_mem (hs i)) Nat.one_pos z = x at hz
  rw [← hz]
  have hh := congrArg (fun m : Spec (.of (Away ℬ (f (s i)))) ⟶ Proj 𝒜 ↦ m z)
    (awayι_comp_gradedMapOfCover f s hs (fun _ ↦ Nat.one_pos) hCover i)
  have hh' : gradedMapOfCover f s hs (fun _ ↦ Nat.one_pos) hCover
      (Proj.awayι ℬ (f (s i)) (f.map_mem (hs i)) Nat.one_pos z) =
      Proj.awayι 𝒜 (s i) (hs i) Nat.one_pos
        (Spec.map (CommRingCat.ofHom (Away.map f (s i))) z) := hh
  rw [hh']
  apply HomogeneousIdeal.ext'
  intro d p hp
  change p ∈ (show ProjectiveSpectrum 𝒜 from _).asHomogeneousIdeal ↔
    f p ∈ (show ProjectiveSpectrum ℬ from _).asHomogeneousIdeal
  rw [awayι_mem_iff (hs i) _ hp]
  erw [awayι_mem_iff (f.map_mem (hs i)) z (f.map_mem hp)]
  change Away.map f (s i) (Away.mk 𝒜 (hs i) d p (by simpa using hp)) ∈
      (show PrimeSpectrum (Away ℬ (f (s i))) from z).asIdeal ↔ _
  simp only [Away.map_mk, GradedRingHom.coe_toRingHom]

end Points

end AbcDConjecture.Remarks.Fermat
