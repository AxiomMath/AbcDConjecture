/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Threshold.ProjCoefficientMap
public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Defs

/-! # Points of polynomial Proj with a unit coordinate -/

@[expose] public section

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {ι : Type}

/-- The coordinate ring of the standard chart where `X i` does not vanish. -/
abbrev coordinateChart (R : Type) [CommRing R] (i : ι) :=
  Away (homogeneousSubmodule ι R) (X i)

/-- The inclusion of the standard affine chart into the literal polynomial Proj. -/
abbrev chartInclusion (R : Type) [CommRing R] (i : ι) :
    Spec (CommRingCat.of (coordinateChart R i)) ⟶ Proj (homogeneousSubmodule ι R) :=
  Proj.awayι _ _ ((mem_homogeneousSubmodule 1 (X i)).mpr (isHomogeneous_X R i)) Nat.one_pos

/-- The standard degree-zero ratio `X j / X i`. -/
abbrev chartRatio (R : Type) [CommRing R] (i j : ι) : coordinateChart R i :=
  HomogeneousLocalization.mk ⟨1, ⟨X j, isHomogeneous_X _ _⟩,
    ⟨X i, isHomogeneous_X _ _⟩, Submonoid.mem_powers _⟩

/-- Evaluation on the degree-zero localization in the chart of a unit coordinate. -/
def coordinateEval (φ : R →+* S) (a : ι → S) (i : ι)
    (hi : IsUnit (a i)) : coordinateChart R i →+* S :=
  let e := eval₂Hom φ a
  let f : Localization.Away (X i : MvPolynomial ι R) →+* S :=
    IsLocalization.Away.lift (X i) (show IsUnit (e (X i)) by simpa [e] using hi)
  f.comp (algebraMap (coordinateChart R i) (Localization.Away (X i : MvPolynomial ι R)))

/-- Evaluation on the chart takes constants to their images under the coefficient map. -/
theorem coordinateEval_C (φ : R →+* S) (a : ι → S) (i : ι)
    (hi : IsUnit (a i)) (r : R) :
    coordinateEval φ a i hi
      (algebraMap (homogeneousSubmodule ι R 0) (coordinateChart R i)
        (algebraMap R (homogeneousSubmodule ι R 0) r)) = φ r := by
  let L := Localization.Away (X i : MvPolynomial ι R)
  change IsLocalization.Away.lift (S := L) (g := eval₂Hom φ a) (X i)
    (by simpa using hi) (algebraMap (coordinateChart R i) L
      (algebraMap (homogeneousSubmodule ι R 0) _ _)) = _
  rw [← IsScalarTower.algebraMap_apply (homogeneousSubmodule ι R 0) (coordinateChart R i) L,
    IsScalarTower.algebraMap_apply (homogeneousSubmodule ι R 0) (MvPolynomial ι R) L,
    SetLike.GradeZero.algebraMap_apply, SetLike.GradeZero.coe_algebraMap,
    IsLocalization.Away.lift_eq]
  exact eval₂Hom_C _ _ _

/-- The projective point defined by coordinates in a chart with a unit coordinate. -/
def coordinatePoint (φ : R →+* S) (a : ι → S) (i : ι) (hi : IsUnit (a i)) :
    Spec (CommRingCat.of S) ⟶ Proj (homogeneousSubmodule ι R) :=
  Spec.map (CommRingCat.ofHom (coordinateEval φ a i hi)) ≫ chartInclusion R i

/-- The chart lies over the base via the inclusion of constants. -/
theorem chartInclusion_projection {n : ℕ} (i : Fin n) :
    chartInclusion R i ≫ projection R n = Spec.map (CommRingCat.ofHom
      ((algebraMap (homogeneousSubmodule (Fin n) R 0) (coordinateChart R i)).comp
        (algebraMap R (homogeneousSubmodule (Fin n) R 0)))) := by
  unfold chartInclusion projection
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

/-- The coordinate point lies over the given coefficient map. -/
theorem coordinatePoint_projection {n : ℕ} (φ : R →+* S) (a : Fin n → S) (i : Fin n)
    (hi : IsUnit (a i)) : coordinatePoint φ a i hi ≫ projection R n =
      Spec.map (CommRingCat.ofHom φ) := by
  rw [coordinatePoint, Category.assoc, chartInclusion_projection, ← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext (coordinateEval_C φ a i hi))

/-- Evaluation of a representative `f / X i ^ d`, with the unit denominator cleared. -/
theorem coordinateEval_mk (φ : R →+* S) (a : ι → S) (i : ι) (hi : IsUnit (a i))
    {d : ℕ} {f : MvPolynomial ι R} (hf : f ∈ homogeneousSubmodule ι R (d • (1 : ℕ))) :
    coordinateEval φ a i hi (Away.mk (homogeneousSubmodule ι R)
      ((mem_homogeneousSubmodule 1 (X i)).mpr (isHomogeneous_X R i)) d f hf) * a i ^ d =
      eval₂Hom φ a f := by
  let L := Localization.Away (X i : MvPolynomial ι R)
  let z : Submonoid.powers (X i : MvPolynomial ι R) := ⟨X i ^ d, d, rfl⟩
  have hu : IsUnit (eval₂Hom φ a (X i)) := by simpa only [eval₂Hom_X'] using hi
  change IsLocalization.Away.lift (S := L) (X i) hu (Localization.mk f z) * a i ^ d = _
  rw [Localization.mk_eq_mk', IsLocalization.Away.lift, mul_comm]
  have hz : eval₂Hom φ a (z : MvPolynomial ι R) = a i ^ d := by simp [z]
  rw [← hz]
  exact ((IsLocalization.lift_mk'_spec (M := Submonoid.powers (X i)) (S := L)
    (g := eval₂Hom φ a) _ f _ z).mp rfl).symm

/-- The standard chart equation of a degree-`d` polynomial evaluates to its value divided by
the `d`th power of the unit coordinate. -/
theorem coordinateEval_localizationElem (φ : R →+* S) (a : ι → S)
    (i : ι) (hi : IsUnit (a i)) {d : ℕ} {f : MvPolynomial ι R}
    (hf : f.IsHomogeneous d) :
    coordinateEval φ a i hi (Away.isLocalizationElem ((mem_homogeneousSubmodule 1 (X i)).mpr
      (isHomogeneous_X R i)) ((mem_homogeneousSubmodule d f).mpr hf)) * a i ^ d =
      eval₂Hom φ a f := by
  have hf' : f ∈ homogeneousSubmodule ι R (d • (1 : ℕ)) := by
    simpa only [smul_eq_mul, mul_one] using (mem_homogeneousSubmodule d f).mpr hf
  have e : Away.isLocalizationElem ((mem_homogeneousSubmodule 1 (X i)).mpr
      (isHomogeneous_X R i)) ((mem_homogeneousSubmodule d f).mpr hf) =
      Away.mk (homogeneousSubmodule ι R)
        ((mem_homogeneousSubmodule 1 (X i)).mpr (isHomogeneous_X R i)) d f hf' := by
    apply val_injective
    let z : Submonoid.powers (X i : MvPolynomial ι R) := ⟨X i ^ d, d, rfl⟩
    change Localization.mk (f ^ 1) z = Localization.mk f z
    rw [pow_one]
  rw [e, coordinateEval_mk φ a i hi hf']

/-- The image of a ratio under chart evaluation, before division by the unit coordinate. -/
theorem coordinateEval_chartRatio (φ : R →+* S) (a : ι → S) (i j : ι)
    (hi : IsUnit (a i)) : coordinateEval φ a i hi (chartRatio R i j) * a i = a j := by
  have h : Away.isLocalizationElem (𝒜 := homogeneousSubmodule ι R)
      (isHomogeneous_X R i) (isHomogeneous_X R j) = chartRatio R i j := by
    apply val_injective
    change Localization.mk ((X j : MvPolynomial ι R) ^ 1)
      (⟨(X i : MvPolynomial ι R) ^ 1, _⟩ : Submonoid.powers (X i)) =
        Localization.mk (X j) ⟨X i, Submonoid.mem_powers _⟩
    simp
  have hh := coordinateEval_localizationElem φ a i hi (isHomogeneous_X R j)
  change coordinateEval φ a i hi (Away.isLocalizationElem (isHomogeneous_X R i)
    (isHomogeneous_X R j)) * a i ^ 1 = eval₂Hom φ a (X j) at hh
  rw [h, pow_one] at hh
  exact hh.trans (eval₂_X _ _ _)

/-- A homogeneous equation of positive degree vanishes at a point exactly when its evaluation
belongs to the prime of the source. -/
theorem coordinatePoint_mem_zeroLocus (φ : R →+* S) (a : ι → S)
    (i : ι) (hi : IsUnit (a i)) (s : PrimeSpectrum S) {d : ℕ} {f : MvPolynomial ι R}
    (hf : f.IsHomogeneous d) (hd : 0 < d) :
    coordinatePoint φ a i hi s ∈ ProjectiveSpectrum.zeroLocus (homogeneousSubmodule ι R) {f} ↔
      eval₂Hom φ a f ∈ s.asIdeal := by
  let g : coordinateChart R i := Away.isLocalizationElem
    ((mem_homogeneousSubmodule 1 (X i)).mpr (isHomogeneous_X R i))
    ((mem_homogeneousSubmodule d f).mpr hf)
  have hchart : chartInclusion R i ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule ι R) f =
      PrimeSpectrum.basicOpen g :=
    Proj.awayι_preimage_basicOpen (homogeneousSubmodule ι R)
      ((mem_homogeneousSubmodule 1 (X i)).mpr (isHomogeneous_X R i)) Nat.one_pos
      ((mem_homogeneousSubmodule d f).mpr hf) hd
  have he : coordinateEval φ a i hi g * a i ^ d = eval₂Hom φ a f :=
    coordinateEval_localizationElem φ a i hi hf
  let t : Spec (CommRingCat.of S) := s
  have hb : coordinatePoint φ a i hi s ∈ Proj.basicOpen (homogeneousSubmodule ι R) f ↔
      eval₂Hom φ a f ∉ s.asIdeal := by
    change t ∈ (coordinatePoint φ a i hi ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule ι R) f) ↔ _
    rw [coordinatePoint, Scheme.Hom.comp_preimage, hchart, SpecMap_preimage_basicOpen]
    change coordinateEval φ a i hi g ∉ s.asIdeal ↔ _
    rw [← he, mul_comm, Ideal.unit_mul_mem_iff_mem _ (hi.pow d)]
  rw [← not_iff_not]
  exact (Set.ext_iff.mp (ProjectiveSpectrum.basicOpen_eq_zeroLocus_compl
    (homogeneousSubmodule ι R) f) (coordinatePoint φ a i hi s)).symm.trans hb

/-- The homogeneous vanishing test also includes degree zero. -/
theorem coordinatePoint_mem_zeroLocus_iff (φ : R →+* S) (a : ι → S)
    (i : ι) (hi : IsUnit (a i)) (s : PrimeSpectrum S) {d : ℕ} {f : MvPolynomial ι R}
    (hf : f.IsHomogeneous d) :
    coordinatePoint φ a i hi s ∈ ProjectiveSpectrum.zeroLocus (homogeneousSubmodule ι R) {f} ↔
      eval₂Hom φ a f ∈ s.asIdeal := by
  let z := coordinatePoint φ a i hi s
  have hx : X i ∉ z.asHomogeneousIdeal.toIdeal := by
    intro h
    have hm := (coordinatePoint_mem_zeroLocus φ a i hi s (isHomogeneous_X R i)
      Nat.one_pos).mp (fun _ h' ↦ Set.mem_singleton_iff.mp h' ▸ h)
    exact s.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using hm) hi)
  have h := coordinatePoint_mem_zeroLocus φ a i hi s ((isHomogeneous_X R i).mul hf) (by omega)
  have hz (g : MvPolynomial ι R) : z ∈ ProjectiveSpectrum.zeroLocus _ {g} ↔
      g ∈ z.asHomogeneousIdeal.toIdeal :=
    (ProjectiveSpectrum.mem_zeroLocus _ z _).trans Set.singleton_subset_iff
  change z ∈ ProjectiveSpectrum.zeroLocus _ {X i * f} ↔ _ at h
  rw [hz, map_mul, show eval₂Hom φ a (X i) = a i from eval₂_X _ _ _,
    Ideal.unit_mul_mem_iff_mem _ hi] at h
  change z ∈ ProjectiveSpectrum.zeroLocus _ {f} ↔ _
  rw [hz]
  exact ⟨fun hf' ↦ h.mp (Ideal.mul_mem_left _ _ hf'),
    fun hf' ↦ (z.isPrime.mem_or_mem (h.mpr hf')).resolve_left hx⟩

/-- Applying a ring homomorphism to chart evaluation is evaluation at the mapped coordinates. -/
theorem coordinateEval_comp {T : Type} [CommRing T] (ψ : S →+* T)
    (φ : R →+* S) (a : ι → S) (i : ι) (hi : IsUnit (a i)) :
    ψ.comp (coordinateEval φ a i hi) =
      coordinateEval (ψ.comp φ) (ψ ∘ a) i (hi.map ψ) := by
  apply RingHom.ext
  intro z
  obtain ⟨d, f, hf, rfl⟩ := Away.mk_surjective (homogeneousSubmodule ι R)
    (isHomogeneous_X R i) z
  apply ((hi.map ψ).pow d).mul_left_inj.mp
  have h := congrArg ψ (coordinateEval_mk φ a i hi hf)
  rw [map_mul, map_pow] at h
  exact h.trans ((hom_eval₂ f φ ψ a).trans
    (coordinateEval_mk (ψ.comp φ) (ψ ∘ a) i (hi.map ψ) hf).symm)

/-- Precomposing with a map of affine sources maps the tuple by its ring homomorphism. -/
theorem coordinatePoint_precomp {T : Type} [CommRing T] (ψ : S →+* T)
    (φ : R →+* S) (a : ι → S) (i : ι) (hi : IsUnit (a i)) :
    Spec.map (CommRingCat.ofHom ψ) ≫ coordinatePoint φ a i hi =
      coordinatePoint (ψ.comp φ) (ψ ∘ a) i (hi.map ψ) := by
  rw [coordinatePoint, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (ψ.comp (coordinateEval φ a i hi))) ≫ chartInclusion R i = _
  rw [coordinateEval_comp]
  rfl

open ProjCoefficientChange in
/-- Postcomposing with the projective coefficient map composes the coefficient homomorphisms. -/
theorem coordinatePoint_comp_projMap {B : Type} [CommRing B] (θ : R →+* B)
    (φ : B →+* S) (a : ι → S) (i : ι) (hi : IsUnit (a i)) :
    coordinatePoint φ a i hi ≫ Proj.map (gradedMap θ) (irrelevant_le_map θ) =
      coordinatePoint (φ.comp θ) a i hi := by
  let lift (x : MvPolynomial ι B) (hx : gradedMap θ (X i) = x) :
      coordinateChart R i →+* Away (homogeneousSubmodule ι B) x :=
    HomogeneousLocalization.map (gradedMap θ) <| Submonoid.powers_le.mpr (by
      change gradedMap θ (X i) ∈ Submonoid.powers x
      rw [hx]
      exact Submonoid.mem_powers _)
  have hchart (x : MvPolynomial ι B) (hx : gradedMap θ (X i) = x)
      (hx₁ : x ∈ homogeneousSubmodule ι B 1) :
      Proj.awayι (homogeneousSubmodule ι B) x hx₁ Nat.one_pos ≫
          Proj.map (gradedMap θ) (irrelevant_le_map θ) =
        Spec.map (CommRingCat.ofHom (lift x hx)) ≫ chartInclusion R i := by
    subst x
    exact Proj.awayι_comp_map (gradedMap θ) (irrelevant_le_map θ) Nat.one_pos (X i)
      ((mem_homogeneousSubmodule 1 (X i)).mpr (isHomogeneous_X R i))
  have hx : gradedMap θ (X i) = X i := MvPolynomial.map_X θ i
  have hchart' : chartInclusion B i ≫ Proj.map (gradedMap θ) (irrelevant_le_map θ) =
      Spec.map (CommRingCat.ofHom (lift (X i) hx)) ≫ chartInclusion R i :=
    hchart (X i) hx ((mem_homogeneousSubmodule 1 (X i)).mpr (isHomogeneous_X B i))
  have heval : (coordinateEval φ a i hi).comp (lift (X i) hx) =
      coordinateEval (φ.comp θ) a i hi := by
    apply RingHom.ext
    intro z
    let hX := (mem_homogeneousSubmodule 1 (X i)).mpr (isHomogeneous_X R i)
    obtain ⟨d, f, hf, rfl⟩ := Away.mk_surjective (homogeneousSubmodule ι R) hX z
    have hf' : MvPolynomial.map θ f ∈ homogeneousSubmodule ι B (d • (1 : ℕ)) :=
      (gradedMap θ).map_mem hf
    have hmk : lift (X i) hx (Away.mk (homogeneousSubmodule ι R) hX d f hf) =
        Away.mk (homogeneousSubmodule ι B)
          ((mem_homogeneousSubmodule 1 (X i)).mpr (isHomogeneous_X B i)) d
          (MvPolynomial.map θ f) hf' := by
      dsimp only [lift, Away.mk]
      rw [HomogeneousLocalization.map_mk]
      apply congrArg HomogeneousLocalization.mk
      refine NumDenSameDeg.ext _ rfl rfl ?_
      exact (map_pow (gradedMap θ) (X i) d).trans (congrArg (· ^ d) hx)
    apply (hi.pow d).mul_left_inj.mp
    rw [RingHom.comp_apply, hmk, coordinateEval_mk φ a i hi hf',
      coordinateEval_mk (φ.comp θ) a i hi hf]
    exact eval₂Hom_map_hom θ a φ f
  rw [coordinatePoint, Category.assoc, hchart', ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((coordinateEval φ a i hi).comp (lift (X i) hx))) ≫
    chartInclusion R i = _
  rw [heval]
  rfl

end

end AbcDConjecture.Threshold
