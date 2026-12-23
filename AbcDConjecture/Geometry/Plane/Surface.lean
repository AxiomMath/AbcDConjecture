/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Data.DFinsupp.Defs
import Mathlib.Data.PNat.Notation
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Ideal.Maps

/-! # The signed projective hypersurface -/

public section

open AlgebraicGeometry CategoryTheory DirectSum HomogeneousLocalization
open scoped BigOperators

noncomputable section

namespace AbcDConjecture.Plane

universe u

namespace SurfaceAux

variable {R : Type u} [CommRing R] {σ : Type u} [SetLike σ R] [AddSubgroupClass σ R]
  (A : ℕ → σ) [GradedRing A] (I : Ideal R)

/-- The degree-`d` subgroup of a quotient, given by the image of the original graded piece. -/
@[expose] def quotientGrade (d : ℕ) : AddSubgroup (R ⧸ I) :=
  (AddSubgroup.ofClass (A d)).map (Ideal.Quotient.mk I).toAddMonoidHom

private def quotientGradeMap (d : ℕ) : A d →+ quotientGrade A I d where
  toFun x := ⟨Ideal.Quotient.mk I x, ⟨x, x.property, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero (Ideal.Quotient.mk I))
  map_add' x y := Subtype.ext (map_add (Ideal.Quotient.mk I) (x : R) (y : R))

private def quotientDecompose (hI : I.IsHomogeneous A) : (R ⧸ I) →+ ⨁ d, quotientGrade A I d :=
  QuotientAddGroup.lift I.toAddSubgroup
    ((DirectSum.map (quotientGradeMap A I)).comp (DirectSum.decomposeAddEquiv A).toAddMonoidHom)
    (fun r hr ↦ by
      apply DFinsupp.ext
      intro d
      simp only [AddMonoidHom.comp_apply, DirectSum.map_apply, DFinsupp.zero_apply]
      exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (hI d hr)))

private theorem quotientDecompose_mk (hI : I.IsHomogeneous A) (r : R) :
    quotientDecompose A I hI (Ideal.Quotient.mk I r) =
      DirectSum.map (quotientGradeMap A I) (DirectSum.decompose A r) := rfl

/-- A quotient by a homogeneous ideal inherits the grading of the original ring. -/
@[instance_reducible] def quotientGradedRing (hI : I.IsHomogeneous A) :
    GradedRing (quotientGrade A I) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, map_one (Ideal.Quotient.mk I)⟩
  mul_mem := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, SetLike.mul_mem_graded hx hy, map_mul (Ideal.Quotient.mk I) x y⟩
  toDecomposition := DirectSum.Decomposition.ofAddHom (quotientGrade A I) (quotientDecompose A I hI)
    (by
      ext z
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      have h : (DirectSum.coeAddMonoidHom (quotientGrade A I)).comp
          (DirectSum.map (quotientGradeMap A I)) =
          (Ideal.Quotient.mk I).toAddMonoidHom.comp (DirectSum.coeAddMonoidHom A) := by
        ext d x
        simp [quotientGradeMap]
      have hz := (DirectSum.decompose A).symm_apply_apply r
      change DirectSum.coeAddMonoidHom A (DirectSum.decompose A r) = r at hz
      simpa [quotientDecompose_mk, hz] using DFunLike.congr_fun h (DirectSum.decompose A r))
    (by
      ext d z : 2
      obtain ⟨r, hr, hq⟩ := z.property
      let x : A d := ⟨r, hr⟩
      have hz : quotientGradeMap A I d x = z := Subtype.ext hq
      simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
      rw [← hz]
      change quotientDecompose A I hI (Ideal.Quotient.mk I r) =
        DirectSum.of _ d (quotientGradeMap A I d x)
      rw [quotientDecompose_mk, DirectSum.decompose_of_mem A hr, DirectSum.map_of])

end SurfaceAux

section ClosedImmersion

variable {R S σ τ : Type u} [CommRing R] [CommRing S] [SetLike σ R] [AddSubgroupClass σ R]
  [SetLike τ S] [AddSubgroupClass τ S] {A : ℕ → σ} {B : ℕ → τ} [GradedRing A] [GradedRing B]
  (q : A →+*ᵍ B)

/-- A graded map surjective on each degree has image of the irrelevant ideal containing
all positive-degree elements of the target. -/
theorem irrelevant_le_map_of_lifts
    (hq : ∀ d, ∀ y ∈ B d, ∃ x ∈ A d, q x = y) :
    HomogeneousIdeal.irrelevant B ≤ (HomogeneousIdeal.irrelevant A).map q := by
  change (HomogeneousIdeal.irrelevant B).toIdeal ≤ ((HomogeneousIdeal.irrelevant A).map q).toIdeal
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro d hd y hy
  obtain ⟨x, hx, rfl⟩ := hq d y hy
  exact Ideal.mem_map_of_mem q.toRingHom (HomogeneousIdeal.mem_irrelevant_of_mem A hd hx)

private theorem awayMap_surjective_of_lifts
    (hq : ∀ d, ∀ y ∈ B d, ∃ x ∈ A d, q x = y) {d : ℕ} {s : R} (hs : s ∈ A d) :
    Function.Surjective (Away.map q s) := by
  intro z
  obtain ⟨m, y, hy, rfl⟩ := Away.mk_surjective B (q.2 hs) z
  obtain ⟨x, hx, rfl⟩ := hq (m • d) y hy
  exact ⟨Away.mk A hs m x hx, Away.map_mk q s hs m x hx⟩

/-- A graded map surjective on each degree induces a closed immersion of projective spectra
when it induces a morphism on all of the source. -/
theorem projMap_isClosedImmersion_of_lifts
    (hq : ∀ d, ∀ y ∈ B d, ∃ x ∈ A d, q x = y)
    (hirr : HomogeneousIdeal.irrelevant B ≤ (HomogeneousIdeal.irrelevant A).map q) :
    IsClosedImmersion (Proj.map q hirr) := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
    (Proj.affineOpenCover A).openCover
  intro j
  let i : (d : ℕ+) × A d.val := j
  let s : R := i.2.val
  have hs : s ∈ A i.1.val := i.2.property
  have hd : 0 < i.1.val := i.1.property
  let g := Spec.map (CommRingCat.ofHom (Away.map q s))
  have h := IsOpenImmersion.isPullback g (Proj.awayι B (q s) (q.2 hs) hd)
    (Proj.awayι A s hs hd) (Proj.map q hirr) (Proj.awayι_comp_map q hirr hd s hs) (by
      rw [Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.map_preimage_basicOpen])
  have hg : IsClosedImmersion g :=
    IsClosedImmersion.spec_of_surjective _ (awayMap_surjective_of_lifts q hq hs)
  change IsClosedImmersion (Limits.pullback.snd (Proj.map q hirr) (Proj.awayι A s hs hd))
  rw [← h.flip.isoPullback_inv_snd]
  infer_instance

end ClosedImmersion

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type u) [Field K]

/-- The ordinary total-degree grading on the ring of homogeneous coordinates. -/
abbrev projectiveGrading := MvPolynomial.homogeneousSubmodule (Fin 4) K

/-- Projective three-space over `K`. -/
@[expose] def projectiveSpace : Scheme.{u} := Proj (projectiveGrading K)

/-- The structure morphism of projective three-space over `K`. -/
@[expose] def projectiveSpaceToSpec : projectiveSpace K ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero (projectiveGrading K) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (projectiveGrading K 0)))

variable {K}

/-- The degree-`n` equation with coefficients given by the signs `a`. -/
@[expose] def signedPolynomial (n : ℕ) (a : Fin 4 → Kˣ) : MvPolynomial (Fin 4) K :=
  ∑ i, MvPolynomial.C (a i : K) * MvPolynomial.X i ^ n

/-- Every term of the defining equation has degree `n`. -/
theorem signedPolynomial_mem (n : ℕ) (a : Fin 4 → Kˣ) :
    signedPolynomial n a ∈ projectiveGrading K n := by
  apply Submodule.sum_mem
  intro i _
  exact MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _

variable (n : ℕ) (a : Fin 4 → Kˣ)

/-- The principal ideal of the signed equation, without taking its radical. -/
@[expose] def signedSurfaceIdeal : Ideal (MvPolynomial (Fin 4) K) :=
  Ideal.span {signedPolynomial n a}

/-- The ideal of the signed equation is homogeneous. -/
theorem signedSurfaceIdeal_isHomogeneous :
    (signedSurfaceIdeal n a).IsHomogeneous (projectiveGrading K) := by
  apply Ideal.homogeneous_span
  rintro _ (rfl : _ = _)
  exact ⟨n, signedPolynomial_mem n a⟩

/-- The homogeneous coordinate ring of the signed hypersurface. -/
abbrev signedSurfaceRing := MvPolynomial (Fin 4) K ⧸ signedSurfaceIdeal n a

/-- The quotient grading on the homogeneous coordinate ring. -/
@[expose] def signedSurfaceGrading (d : ℕ) : AddSubgroup (signedSurfaceRing n a) :=
  SurfaceAux.quotientGrade (projectiveGrading K) (signedSurfaceIdeal n a) d

instance signedSurfaceGradedRing : GradedRing (signedSurfaceGrading n a) :=
  SurfaceAux.quotientGradedRing (projectiveGrading K) (signedSurfaceIdeal n a)
    (signedSurfaceIdeal_isHomogeneous n a)

/-- The graded quotient map of the homogeneous coordinate ring. -/
@[expose] def signedSurfaceQuotient : projectiveGrading K →+*ᵍ signedSurfaceGrading n a where
  toRingHom := Ideal.Quotient.mk (signedSurfaceIdeal n a)
  map_mem := fun hx ↦ ⟨_, hx, rfl⟩

private theorem signedSurfaceQuotient_lifts (d : ℕ) (y : signedSurfaceRing n a)
    (hy : y ∈ signedSurfaceGrading n a d) :
    ∃ x ∈ projectiveGrading K d, signedSurfaceQuotient n a x = y :=
  hy

/-- The graded quotient map surjects onto the irrelevant ideal. -/
theorem signedSurface_irrelevant_le_map :
    HomogeneousIdeal.irrelevant (signedSurfaceGrading n a) ≤
      (HomogeneousIdeal.irrelevant (projectiveGrading K)).map (signedSurfaceQuotient n a) :=
  irrelevant_le_map_of_lifts _ (signedSurfaceQuotient_lifts n a)

/-- The signed hypersurface in projective three-space, with its full scheme structure. -/
@[expose] def signedSurface : Scheme.{u} :=
  Proj (signedSurfaceGrading n a)

/-- The inclusion of the signed hypersurface into projective three-space. -/
@[expose] def signedSurfaceι : signedSurface n a ⟶ projectiveSpace K :=
  Proj.map (signedSurfaceQuotient n a) (signedSurface_irrelevant_le_map n a)

instance signedSurfaceι_isClosedImmersion : IsClosedImmersion (signedSurfaceι n a) :=
  projMap_isClosedImmersion_of_lifts _ (signedSurfaceQuotient_lifts n a)
    (signedSurface_irrelevant_le_map n a)

/-- The structure morphism of the signed hypersurface over `K`. -/
@[expose] def signedSurfaceToSpec : signedSurface n a ⟶ Spec (CommRingCat.of K) :=
  signedSurfaceι n a ≫ projectiveSpaceToSpec K

end AbcDConjecture.Plane
