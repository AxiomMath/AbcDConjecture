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
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import AbcDConjecture.Geometry.Threshold.ChartRing
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! # The Cartesian coefficient-change square for polynomial projective spectra -/

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial

open CategoryTheory.Limits HomogeneousLocalization ProjCoefficientChange

namespace ProjCoefficientChange

noncomputable section Charts

variable {ι R S : Type} [CommRing R] [CommRing S]

/-- Degree-zero localization at the chart coordinate. -/
public abbrev chartRing (R : Type) [CommRing R] {ι : Type} (i : ι) :=
  Away (homogeneousSubmodule ι R) (X i)

/-- Standard affine chart of the polynomial projective scheme. -/
public abbrev chartι (R : Type) [CommRing R] {ι : Type} (i : ι) :
    Spec (CommRingCat.of (chartRing R i)) ⟶ Proj (homogeneousSubmodule ι R) :=
  Proj.awayι (homogeneousSubmodule ι R) (X i)
    ((mem_homogeneousSubmodule 1 (X i)).mpr (isHomogeneous_X R i)) one_pos

/-- The constants in the standard chart ring. -/
public abbrev chartC (R : Type) [CommRing R] {ι : Type} (i : ι) :
    R →+* chartRing R i :=
  (algebraMap (homogeneousSubmodule ι R 0) (chartRing R i)).comp
    (algebraMap R (homogeneousSubmodule ι R 0))

/-- Projection to the coefficient ring for arbitrary variable index. -/
public abbrev structureMap (R : Type) [CommRing R] (ι : Type) :
    Proj (homogeneousSubmodule ι R) ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (homogeneousSubmodule ι R) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (homogeneousSubmodule ι R 0)))

/-- The morphism given by changing coefficients and fixing all variables. -/
public abbrev coeffProj (φ : R →+* S) (ι : Type) :
    Proj (homogeneousSubmodule ι S) ⟶ Proj (homogeneousSubmodule ι R) :=
  Proj.map (gradedMap φ) (irrelevant_le_map φ)

/-- The localized graded map, with the image of the inverted element given explicitly. -/
@[expose] public noncomputable def chartMapAt (φ : R →+* S) (i : ι) {s : MvPolynomial ι S}
    (hs : gradedMap φ (X i) = s) : chartRing R i →+* Away (homogeneousSubmodule ι S) s :=
  HomogeneousLocalization.map (gradedMap φ) <| by
    refine Submonoid.powers_le.mpr ?_
    change gradedMap φ (X i) ∈ Submonoid.powers s
    rw [hs]
    exact Submonoid.mem_powers _

/-- The coefficient ring map on the degree-zero chart localizations. -/
public noncomputable abbrev chartMap (φ : R →+* S) (i : ι) :
    chartRing R i →+* chartRing S i :=
  chartMapAt φ i (MvPolynomial.map_X φ i)

/-- On constants `chartMap` is the given map of base rings. -/
public lemma chartMap_C (φ : R →+* S) (i : ι) (r : R) :
    chartMap φ i (chartC R i r) = chartC S i (φ r) := by
  change HomogeneousLocalization.map _ _ (HomogeneousLocalization.mk _) =
    HomogeneousLocalization.mk _
  rw [HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  refine NumDenSameDeg.ext _ rfl ?_ ?_
  · exact MvPolynomial.map_C φ r
  · exact map_one (gradedMap (ι := ι) φ)

/-- The coordinate ratio `X j / X i`, as a homogeneous fraction. -/
public abbrev ratio (R : Type) [CommRing R] (i j : ι) : chartRing R i :=
  HomogeneousLocalization.mk ⟨1, ⟨X j, isHomogeneous_X R j⟩, ⟨X i, isHomogeneous_X R i⟩,
    Submonoid.mem_powers _⟩

/-- A coefficient change preserves the standard projective ratios. -/
public lemma chartMap_ratio (φ : R →+* S) (i j : ι) :
    chartMap φ i (ratio R i j) = ratio S i j := by
  change HomogeneousLocalization.map _ _ (HomogeneousLocalization.mk _) =
    HomogeneousLocalization.mk _
  rw [HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  exact NumDenSameDeg.ext _ rfl (MvPolynomial.map_X φ j) (MvPolynomial.map_X φ i)

/-- Changing projective coefficients restricts on each chart to the localized ring map. -/
public lemma chartι_comp_coeffProj (φ : R →+* S) (i : ι) :
    chartι S i ≫ coeffProj φ ι = Spec.map (CommRingCat.ofHom (chartMap φ i)) ≫ chartι R i := by
  have h (s : MvPolynomial ι S) (e : gradedMap φ (X i) = s)
      (hs : s ∈ homogeneousSubmodule ι S 1) :
      Proj.awayι (homogeneousSubmodule ι S) s hs one_pos ≫ coeffProj φ ι =
        Spec.map (CommRingCat.ofHom (chartMapAt φ i e)) ≫ chartι R i := by
    subst s
    exact Proj.awayι_comp_map (gradedMap φ) (irrelevant_le_map φ) one_pos (X i)
      (isHomogeneous_X R i)
  exact h (X i) (MvPolynomial.map_X φ i) (isHomogeneous_X S i)

/-- On the standard chart, the structure morphism is induced by the embedding of constants. -/
public lemma chartι_comp_structureMap (R : Type) [CommRing R] (i : ι) :
    chartι R i ≫ structureMap R ι = Spec.map (CommRingCat.ofHom (chartC R i)) := by
  unfold chartι structureMap
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private lemma polynomial_pushout (φ : R →+* S) (J : Type) :
    IsPushout (CommRingCat.ofHom (C : R →+* MvPolynomial J R)) (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (MvPolynomial.map φ))
      (CommRingCat.ofHom (C : S →+* MvPolynomial J S)) := by
  let : Algebra R S := φ.toAlgebra
  have h := CommRingCat.isPushout_of_isPushout R S (MvPolynomial J R) (MvPolynomial J S)
  exact h.flip

private lemma chart_isPullback (φ : R →+* S) (i : ι) :
    IsPullback (Spec.map (CommRingCat.ofHom (chartMap φ i)))
      (chartι S i ≫ structureMap S ι) (chartι R i ≫ structureMap R ι)
      (Spec.map (CommRingCat.ofHom φ)) := by
  rw [chartι_comp_structureMap, chartι_comp_structureMap]
  obtain ⟨eR, hRC, hRX⟩ := projective_chart R ι i
  obtain ⟨eS, hSC, hSX⟩ := projective_chart S ι i
  apply isPullback_SpecMap_of_isPushout
  refine (polynomial_pushout φ {j : ι // j ≠ i}).of_iso (Iso.refl _) eR.toCommRingCatIso
    (Iso.refl _) eS.toCommRingCatIso ?_ (by simp) ?_ ?_
  · exact CommRingCat.hom_ext (RingHom.ext hRC)
  · apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change eS (MvPolynomial.map φ (C r)) = chartMap φ i (eR (C r))
      rw [MvPolynomial.map_C, hSC, hRC]
      exact (chartMap_C φ i r).symm
    · intro j
      change eS (MvPolynomial.map φ (X j)) = chartMap φ i (eR (X j))
      rw [MvPolynomial.map_X, hSX, hRX]
      exact (chartMap_ratio φ i j.val).symm
  · exact CommRingCat.hom_ext (RingHom.ext hSC)

private lemma chartRestriction_isPullback (φ : R →+* S) (i : ι) :
    IsPullback (Spec.map (CommRingCat.ofHom (chartMap φ i))) (chartι S i) (chartι R i)
      (coeffProj φ ι) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (chartι_comp_coeffProj φ i)
  simp only [chartι, Proj.opensRange_awayι, coeffProj, Proj.map_preimage_basicOpen,
    gradedMap_apply, MvPolynomial.map_X]

end Charts

end ProjCoefficientChange

/-- The canonical map of polynomial projective spectra induced by coefficient change is
Cartesian over the coefficient spectra. -/
public theorem proj_map_isPullback (ι : Type) {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) :
    let A := homogeneousSubmodule ι R
    let B := homogeneousSubmodule ι S
    let π := Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap R (A 0)))
    let π' := Proj.toSpecZero B ≫ Spec.map (CommRingCat.ofHom (algebraMap S (B 0)))
    IsPullback (Proj.map (gradedMap (ι := ι) φ) (irrelevant_le_map φ)) π' π
      (Spec.map (CommRingCat.ofHom φ)) := by
  dsimp only
  refine Scheme.isPullback_of_openCover _ _ _ _ (variableCover R ι).openCover fun i ↦ ?_
  change ι at i
  change IsPullback (pullback.snd (coeffProj φ ι) (chartι R i))
    (pullback.fst (coeffProj φ ι) (chartι R i) ≫ structureMap S ι)
    (chartι R i ≫ structureMap R ι) (Spec.map (CommRingCat.ofHom φ))
  let h := (chartRestriction_isPullback φ i).flip
  refine (chart_isPullback φ i).of_iso h.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · simpa only [Iso.refl_hom, Category.comp_id] using h.isoPullback_hom_snd.symm
  · simp only [Iso.refl_hom, Category.comp_id, ← Category.assoc, h.isoPullback_hom_fst]

/-- Changing coefficients in the standard grading gives the scalar extension of the scheme,
and inverse images of the indicated closed sets are obtained by changing coefficients. -/
public theorem proj_scalar_change (ι : Type)
    {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    let A := homogeneousSubmodule ι R
    let B := homogeneousSubmodule ι S
    let π := Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap R (A 0)))
    let π' := Proj.toSpecZero B ≫ Spec.map (CommRingCat.ofHom (algebraMap S (B 0)))
    ∃ q : Proj B ⟶ Proj A, IsPullback q π' π (Spec.map (CommRingCat.ofHom φ)) ∧
      ∀ d (f : MvPolynomial ι R), f.IsHomogeneous d →
        q ⁻¹' ProjectiveSpectrum.zeroLocus A {f} = ProjectiveSpectrum.zeroLocus B {map φ f} := by
  exact ⟨Proj.map (gradedMap φ) (irrelevant_le_map φ), proj_map_isPullback ι φ,
    fun _ f _ ↦ preimage_zeroLocus φ f⟩

end AbcDConjecture.Threshold
