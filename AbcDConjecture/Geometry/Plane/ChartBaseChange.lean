/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.ChartDefs
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
import Mathlib.GroupTheory.MonoidLocalization.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! # Base change for the standard charts of the signed hypersurface -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization MvPolynomial
open scoped BigOperators

namespace AbcDConjecture.Plane

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable (n : ℕ) (a : Fin 4 → Kˣ)

private abbrev extendCoeffs (L : Type) [Field L] [Algebra K L] (a : Fin 4 → Kˣ) : Fin 4 → Lˣ :=
  fun i ↦ Units.map (algebraMap K L).toMonoidHom (a i)

private def polynomialCoeffMap : projectiveGrading K →+*ᵍ projectiveGrading L where
  toRingHom := MvPolynomial.map (algebraMap K L)
  map_mem := fun h ↦ MvPolynomial.IsHomogeneous.map h _

private theorem map_signedPolynomial :
    MvPolynomial.map (algebraMap K L) (signedPolynomial n a) =
      signedPolynomial n (extendCoeffs L a) := by
  simp [signedPolynomial, extendCoeffs]

private theorem span_singleton_le_comap {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : R) (q : S) (h : f p = q) :
    Ideal.span {p} ≤ (Ideal.span {q}).comap f := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.mem_comap.mpr (h ▸ Ideal.subset_span (Set.mem_singleton (f p)))

private def surfaceCoeffMap : signedSurfaceGrading n a →+*ᵍ
    signedSurfaceGrading n (extendCoeffs L a) where
  toRingHom := Ideal.quotientMap _ (MvPolynomial.map (algebraMap K L))
    (span_singleton_le_comap _ _ _ (map_signedPolynomial n a))
  map_mem := by
    rintro d _ ⟨p, hp, rfl⟩
    exact ⟨MvPolynomial.map (algebraMap K L) p, hp.map _, rfl⟩

private theorem surfaceCoeffMap_quotient (p : MvPolynomial (Fin 4) K) :
    surfaceCoeffMap n a (signedSurfaceQuotient n a p) =
      signedSurfaceQuotient n (extendCoeffs L a) (MvPolynomial.map (algebraMap K L) p) := rfl

private theorem surfaceCoeffMap_coord (i : Fin 4) :
    surfaceCoeffMap n a (coordClass n a i) = coordClass n (extendCoeffs L a) i := by
  rw [surfaceCoeffMap_quotient, MvPolynomial.map_X]

private theorem polynomial_irrelevant_le_span (F : Type) [Field F] :
    (HomogeneousIdeal.irrelevant (projectiveGrading F)).toIdeal ≤
      Ideal.span (Set.range (X : Fin 4 → MvPolynomial (Fin 4) F)) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro d hd p hp
  change p ∈ MvPolynomial.idealOfVars (Fin 4) F
  rw [← pow_one (MvPolynomial.idealOfVars (Fin 4) F), MvPolynomial.mem_pow_idealOfVars_iff']
  intro m hm
  exact MvPolynomial.IsHomogeneous.coeff_eq_zero hp (Nat.ne_of_lt (hm.trans_le hd))

private theorem surface_irrelevant_le_span :
    (HomogeneousIdeal.irrelevant (signedSurfaceGrading n a)).toIdeal ≤
      Ideal.span (Set.range (coordClass n a)) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro d hd y hy
  obtain ⟨p, hp, rfl⟩ := hy
  have hm := polynomial_irrelevant_le_span K (HomogeneousIdeal.mem_irrelevant_of_mem _ hd hp)
  have h := Ideal.mem_map_of_mem (signedSurfaceQuotient n a).toRingHom hm
  rwa [Ideal.map_span, ← Set.range_comp] at h

private theorem polynomialCoeffMap_irrelevant :
    HomogeneousIdeal.irrelevant (projectiveGrading L) ≤
      (HomogeneousIdeal.irrelevant (projectiveGrading K)).map (polynomialCoeffMap :
        projectiveGrading K →+*ᵍ projectiveGrading L) := by
  apply (polynomial_irrelevant_le_span L).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  have h := Ideal.mem_map_of_mem (polynomialCoeffMap (K := K) (L := L)).toRingHom
    (HomogeneousIdeal.mem_irrelevant_of_mem (projectiveGrading K) (by decide : 0 < (1 : ℕ))
      (MvPolynomial.isHomogeneous_X K i))
  change (MvPolynomial.map (algebraMap K L) (X i)) ∈ _ at h
  rwa [MvPolynomial.map_X] at h

private theorem surfaceCoeffMap_irrelevant :
    HomogeneousIdeal.irrelevant (signedSurfaceGrading n (extendCoeffs L a)) ≤
      (HomogeneousIdeal.irrelevant (signedSurfaceGrading n a)).map (surfaceCoeffMap n a) := by
  apply (surface_irrelevant_le_span n (extendCoeffs L a)).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  rw [← surfaceCoeffMap_coord n a i]
  exact Ideal.mem_map_of_mem (surfaceCoeffMap n a).toRingHom
    (HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : 0 < (1 : ℕ)) (coordClass_mem i))

private def surfaceCoeffSpec : signedSurface n (extendCoeffs L a) ⟶ signedSurface n a :=
  Proj.map (surfaceCoeffMap n a) (surfaceCoeffMap_irrelevant n a)

private theorem coeffSpec_comp_ι :
    surfaceCoeffSpec (L := L) n a ≫ signedSurfaceι n a =
      signedSurfaceι n (extendCoeffs L a) ≫ Proj.map (polynomialCoeffMap (K := K) (L := L))
        polynomialCoeffMap_irrelevant := by
  change Proj.map (surfaceCoeffMap n a) _ ≫ Proj.map (signedSurfaceQuotient n a) _ =
    Proj.map (signedSurfaceQuotient n (extendCoeffs L a)) _ ≫
      Proj.map (polynomialCoeffMap (K := K) (L := L)) _
  rw [← Proj.map_comp, ← Proj.map_comp]
  rfl

private theorem coeffSpec_preimage_zeroLocus (f : MvPolynomial (Fin 4) K) :
    surfaceCoeffSpec (L := L) n a ⁻¹' surfaceZeroLocus n a f =
      surfaceZeroLocus n (extendCoeffs L a) (MvPolynomial.map (algebraMap K L) f) := by
  ext p
  change (surfaceCoeffSpec n a ≫ signedSurfaceι n a) p ∈
    ProjectiveSpectrum.zeroLocus (projectiveGrading K) {f} ↔
    signedSurfaceι n (extendCoeffs L a) p ∈ ProjectiveSpectrum.zeroLocus (projectiveGrading L) _
  rw [coeffSpec_comp_ι]
  let q : ProjectiveSpectrum (projectiveGrading L) := signedSurfaceι n (extendCoeffs L a) p
  change ProjectiveSpectrum.comapFun (polynomialCoeffMap (K := K) (L := L))
    polynomialCoeffMap_irrelevant q ∈ ProjectiveSpectrum.zeroLocus (projectiveGrading K) {f} ↔
    q ∈ ProjectiveSpectrum.zeroLocus (projectiveGrading L) _
  simp only [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  rfl

private abbrev chartEquation (i : Fin 4) : MvPolynomial {j : Fin 4 // j ≠ i} K :=
  C (a i : K) + ∑ j : {j : Fin 4 // j ≠ i}, C (a j : K) * X j ^ n

private theorem map_chartEquation (i : Fin 4) :
    MvPolynomial.map (algebraMap K L) (chartEquation n a i) =
      chartEquation n (extendCoeffs L a) i := by
  simp [chartEquation, extendCoeffs]

private def chartCoeffMap (i : Fin 4) : SurfaceChartRing n a i →+*
    SurfaceChartRing n (extendCoeffs L a) i :=
  Ideal.quotientMap _ (MvPolynomial.map (algebraMap K L))
    (span_singleton_le_comap _ _ _ (map_chartEquation n a i))

private theorem chartCoeffMap_mk (i : Fin 4) (p : MvPolynomial {j : Fin 4 // j ≠ i} K) :
    chartCoeffMap n a i (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (p.map (algebraMap K L)) := rfl

private theorem chartCoeffMap_X (i : Fin 4) (j : {j : Fin 4 // j ≠ i}) :
    chartCoeffMap (L := L) n a i (Ideal.Quotient.mk _ (X j)) = Ideal.Quotient.mk _ (X j) := by
  rw [chartCoeffMap_mk, MvPolynomial.map_X]

private theorem chartCoeffMap_algebraMap (i : Fin 4) (b : K) :
    chartCoeffMap (L := L) n a i (algebraMap K _ b) = algebraMap L _ (algebraMap K L b) := by
  change chartCoeffMap n a i (Ideal.Quotient.mk _ (C b)) = Ideal.Quotient.mk _ (C _)
  rw [chartCoeffMap_mk, MvPolynomial.map_C]

private theorem chartCoeffMap_isPushout (i : Fin 4) :
    IsPushout (CommRingCat.ofHom (algebraMap K (SurfaceChartRing n a i)))
      (CommRingCat.ofHom (algebraMap K L))
      (CommRingCat.ofHom (chartCoeffMap n a i))
      (CommRingCat.ofHom (algebraMap L (SurfaceChartRing n (extendCoeffs L a) i))) := by
  apply IsPushout.of_isColimit'
    ⟨CommRingCat.hom_ext (RingHom.ext (chartCoeffMap_algebraMap n a i))⟩
  apply PushoutCocone.isColimitAux'
  intro s
  -- Evaluate using the coefficients from the right leg and the variables from the left leg.
  let e : MvPolynomial {j : Fin 4 // j ≠ i} L →+* s.pt :=
    eval₂Hom s.inr.hom (fun j ↦ s.inl.hom (Ideal.Quotient.mk _ (X j)))
  have hcomp : e.comp (MvPolynomial.map (algebraMap K L)) =
      s.inl.hom.comp (Ideal.Quotient.mk (Ideal.span {chartEquation n a i})) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) b
      change s.inl.hom (Ideal.Quotient.mk _ (C b)) = s.inr.hom (algebraMap K L b) at h
      simpa [e] using h.symm
    · intro j
      simp [e]
  have he : e (chartEquation n (extendCoeffs L a) i) = 0 := by
    rw [← map_chartEquation, ← RingHom.comp_apply, hcomp, RingHom.comp_apply]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  let d : SurfaceChartRing n (extendCoeffs L a) i →+* s.pt :=
    Ideal.Quotient.lift (Ideal.span {chartEquation n (extendCoeffs L a) i}) e
      (fun p hp => (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr he) hp : p ∈ RingHom.ker e))
  have hd (p) : d (Ideal.Quotient.mk _ p) = e p := rfl
  refine ⟨CommRingCat.ofHom d, ?_, ?_, ?_⟩
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change d (chartCoeffMap n a i (Ideal.Quotient.mk _ p)) = s.inl.hom (Ideal.Quotient.mk _ p)
    rw [chartCoeffMap_mk, hd]
    exact DFunLike.congr_fun hcomp p
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    change d (Ideal.Quotient.mk _ (C b)) = s.inr.hom b
    rw [hd]
    simp [e]
  · intro m hl hr
    apply CommRingCat.hom_ext
    suffices h : m.hom.comp (Ideal.Quotient.mk _) = e by
      apply RingHom.ext
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact DFunLike.congr_fun h p
    apply MvPolynomial.ringHom_ext
    · intro b
      have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) b
      change m.hom (Ideal.Quotient.mk _ (C b)) = s.inr.hom b at h
      change m.hom (Ideal.Quotient.mk _ (C b)) = e (C b)
      simpa [e] using h
    · intro j
      have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hl) (Ideal.Quotient.mk _ (X j))
      change m.hom (chartCoeffMap n a i (Ideal.Quotient.mk _ (X j))) = _ at h
      change m.hom (Ideal.Quotient.mk _ (X j)) = e (X j)
      simpa [e, chartCoeffMap_X] using h

section Away

variable {R S σ τ : Type} [CommRing R] [CommRing S] [SetLike σ R] [AddSubgroupClass σ R]
  [SetLike τ S] [AddSubgroupClass τ S] {A : ℕ → σ} {B : ℕ → τ} [GradedRing A] [GradedRing B]
  (f : A →+*ᵍ B) {s : R} {t : S}

private def mapAwayAt (h : f s = t) : Away A s →+* Away B t := h ▸ Away.map f s

private theorem mapAwayAt_mk (h : f s = t) {d : ℕ} (hs : s ∈ A d) (ht : t ∈ B d)
    (m : ℕ) (x : R) (hx : x ∈ A (m • d)) :
    mapAwayAt f h (Away.mk A hs m x hx) = Away.mk B ht m (f x) (f.map_mem hx) := by
  subst t
  exact Away.map_mk f s hs m x hx

private theorem awayι_comp_mapAwayAt (h : f s = t) {d : ℕ} (hs : s ∈ A d) (ht : t ∈ B d)
    (hd : 0 < d) (hf : HomogeneousIdeal.irrelevant B ≤ (HomogeneousIdeal.irrelevant A).map f) :
    Proj.awayι B t ht hd ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom (mapAwayAt f h)) ≫ Proj.awayι A s hs hd := by
  subst t
  exact Proj.awayι_comp_map f hf hd s hs

private theorem mapAwayAt_fromZero (h : f s = t) (x : A 0) :
    mapAwayAt f h (fromZeroRingHom A (Submonoid.powers s) x) =
      fromZeroRingHom B (Submonoid.powers t) (f.gradedZeroRingHom x) := by
  subst t
  change Away.map f s (HomogeneousLocalization.mk ⟨0, x, 1, Submonoid.one_mem _⟩) =
    HomogeneousLocalization.mk ⟨0, f.gradedZeroRingHom x, 1, Submonoid.one_mem _⟩
  rw [HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk]
  apply HomogeneousLocalization.val_injective
  change Localization.mk (f x) ⟨f 1, _⟩ = Localization.mk (f x) ⟨1, _⟩
  congr 1
  exact Subtype.ext (map_one f)

end Away

private abbrev surfaceAway (i : Fin 4) := Away (signedSurfaceGrading n a) (coordClass n a i)

private def surfaceAwayι (i : Fin 4) : Spec (.of (surfaceAway n a i)) ⟶ signedSurface n a :=
  Proj.awayι _ _ (coordClass_mem i) (by decide)

private def surfaceAwayC (i : Fin 4) : K →+* surfaceAway n a i :=
  (fromZeroRingHom _ _).comp ((signedSurfaceQuotient n a).gradedZeroRingHom.comp
    (algebraMap K (projectiveGrading K 0)))

private theorem surfaceAwayι_toSpec (i : Fin 4) :
    surfaceAwayι n a i ≫ signedSurfaceToSpec n a =
      Spec.map (CommRingCat.ofHom (surfaceAwayC n a i)) := by
  change Proj.awayι _ _ (coordClass_mem i) (by decide) ≫
    (Proj.map (signedSurfaceQuotient n a) (signedSurface_irrelevant_le_map n a) ≫
      (Proj.toSpecZero (projectiveGrading K) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (projectiveGrading K 0))))) = _
  rw [← Category.assoc, Proj.awayι_comp_map (signedSurfaceQuotient n a) _
    (by decide : 0 < (1 : ℕ)) (X i) (MvPolynomial.isHomogeneous_X K i)]
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc (projectiveGrading K) (X i)
    (MvPolynomial.isHomogeneous_X K i) (by decide)]
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f : K →+* surfaceAway n a i => Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  intro b
  exact mapAwayAt_fromZero (signedSurfaceQuotient n a) rfl (algebraMap K (projectiveGrading K 0) b)

private def surfaceAwayCoeffMap (i : Fin 4) : surfaceAway n a i →+*
    surfaceAway n (extendCoeffs L a) i :=
  mapAwayAt (surfaceCoeffMap n a) (surfaceCoeffMap_coord n a i)

private theorem surfaceAwayCoeffMap_C (i : Fin 4) (b : K) :
    surfaceAwayCoeffMap n a i (surfaceAwayC n a i b) =
      surfaceAwayC n (extendCoeffs L a) i (algebraMap K L b) := by
  change mapAwayAt (surfaceCoeffMap n a) (surfaceCoeffMap_coord n a i)
    (fromZeroRingHom (signedSurfaceGrading n a) _ _) = _
  rw [mapAwayAt_fromZero]
  apply congrArg (fromZeroRingHom (signedSurfaceGrading n (extendCoeffs L a)) _)
  apply Subtype.ext
  change surfaceCoeffMap n a (signedSurfaceQuotient n a (C b)) =
    signedSurfaceQuotient n (extendCoeffs L a) (C (algebraMap K L b))
  rw [surfaceCoeffMap_quotient, MvPolynomial.map_C]

private theorem surfaceAwayι_comp_coeffSpec (i : Fin 4) :
    surfaceAwayι n (extendCoeffs L a) i ≫ surfaceCoeffSpec n a =
      Spec.map (CommRingCat.ofHom (surfaceAwayCoeffMap n a i)) ≫ surfaceAwayι n a i :=
  awayι_comp_mapAwayAt _ (surfaceCoeffMap_coord n a i) (coordClass_mem i) (coordClass_mem i)
    (by decide) _

private theorem surfaceAwayCoeffMap_ratio (i j : Fin 4) :
    surfaceAwayCoeffMap n a i (chartRatio n a i j) = chartRatio n (extendCoeffs L a) i j := by
  rw [chartRatio_eq_mk, chartRatio_eq_mk]
  change mapAwayAt (surfaceCoeffMap n a) (surfaceCoeffMap_coord n a i) _ = _
  rw [mapAwayAt_mk _ _ _ (coordClass_mem (a := extendCoeffs L a) i)]
  have hx : (⟨surfaceCoeffMap (L := L) n a (coordClass n a j),
      (surfaceCoeffMap n a).map_mem (coordClass_mem j)⟩ :
        signedSurfaceGrading n (extendCoeffs L a) (1 • (1 : ℕ))) =
      ⟨coordClass n (extendCoeffs L a) j, coordClass_mem j⟩ :=
    Subtype.ext (surfaceCoeffMap_coord n a j)
  exact congrArg (fun x : signedSurfaceGrading n (extendCoeffs L a) (1 • (1 : ℕ)) ↦
    Away.mk _ (coordClass_mem (a := extendCoeffs L a) i) 1 x.val x.property) hx

private def chartIso {i : Fin 4} (c : ChartPresentation n a i) :
    Spec (.of (SurfaceChartRing n a i)) ≅ Spec (.of (surfaceAway n a i)) :=
  Scheme.Spec.mapIso c.equiv.toCommRingCatIso.op

private theorem chart_equiv_C {i : Fin 4} (c : ChartPresentation n a i)
    (hc : c.ι ≫ signedSurfaceToSpec n a = Spec.algebraMap K (SurfaceChartRing n a i)) (b : K) :
    c.equiv (surfaceAwayC n a i b) = algebraMap K (SurfaceChartRing n a i) b := by
  change Spec.map (CommRingCat.ofHom c.equiv.toRingHom) ≫ surfaceAwayι n a i ≫
    signedSurfaceToSpec n a = _ at hc
  rw [surfaceAwayι_toSpec, ← Spec.map_comp] at hc
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hc)) b

private theorem chart_equiv_coeffMap {i : Fin 4} (cK : ChartPresentation n a i)
    (cL : ChartPresentation n (extendCoeffs L a) i)
    (hK : cK.ι ≫ signedSurfaceToSpec n a = Spec.algebraMap K (SurfaceChartRing n a i))
    (hL : cL.ι ≫ signedSurfaceToSpec n (extendCoeffs L a) =
      Spec.algebraMap L (SurfaceChartRing n (extendCoeffs L a) i)) :
    cL.equiv.toRingHom.comp (surfaceAwayCoeffMap n a i) =
      (chartCoeffMap n a i).comp cK.equiv.toRingHom := by
  let h := (cL.equiv.toRingHom.comp (surfaceAwayCoeffMap n a i)).comp cK.equiv.symm.toRingHom
  have hφ : h = chartCoeffMap n a i := by
    suffices h' : h.comp (Ideal.Quotient.mk _) = (chartCoeffMap n a i).comp (Ideal.Quotient.mk _) by
      apply RingHom.ext
      intro z
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact DFunLike.congr_fun h' p
    apply MvPolynomial.ringHom_ext
    · intro b
      change cL.equiv (surfaceAwayCoeffMap n a i (cK.equiv.symm (algebraMap K _ b))) =
        chartCoeffMap n a i (algebraMap K _ b)
      rw [← chart_equiv_C n a cK hK b, RingEquiv.symm_apply_apply, surfaceAwayCoeffMap_C,
        chart_equiv_C n (extendCoeffs L a) cL hL, chart_equiv_C n a cK hK,
        chartCoeffMap_algebraMap]
    · intro j
      change cL.equiv (surfaceAwayCoeffMap n a i (cK.equiv.symm (Ideal.Quotient.mk _ (X j)))) =
        chartCoeffMap n a i (Ideal.Quotient.mk _ (X j))
      rw [← cK.ratio j, RingEquiv.symm_apply_apply, surfaceAwayCoeffMap_ratio, cL.ratio,
        cK.ratio, chartCoeffMap_X]
  apply RingHom.ext
  intro x
  have hx := DFunLike.congr_fun hφ (cK.equiv x)
  change cL.equiv (surfaceAwayCoeffMap n a i (cK.equiv.symm (cK.equiv x))) = _ at hx
  rw [RingEquiv.symm_apply_apply] at hx
  exact hx

private theorem chartIso_comp_coeffSpec {i : Fin 4} (cK : ChartPresentation n a i)
    (cL : ChartPresentation n (extendCoeffs L a) i)
    (hK : cK.ι ≫ signedSurfaceToSpec n a = Spec.algebraMap K (SurfaceChartRing n a i))
    (hL : cL.ι ≫ signedSurfaceToSpec n (extendCoeffs L a) =
      Spec.algebraMap L (SurfaceChartRing n (extendCoeffs L a) i)) :
    (chartIso n (extendCoeffs L a) cL).hom ≫
      Spec.map (CommRingCat.ofHom (surfaceAwayCoeffMap n a i)) =
      Spec.map (CommRingCat.ofHom (chartCoeffMap n a i)) ≫ (chartIso n a cK).hom := by
  change Spec.map (CommRingCat.ofHom cL.equiv.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (surfaceAwayCoeffMap n a i)) =
    Spec.map (CommRingCat.ofHom (chartCoeffMap n a i)) ≫
      Spec.map (CommRingCat.ofHom cK.equiv.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    chart_equiv_coeffMap n a cK cL hK hL]

private theorem chartι_comp_coeffSpec {i : Fin 4} (cK : ChartPresentation n a i)
    (cL : ChartPresentation n (extendCoeffs L a) i)
    (hK : cK.ι ≫ signedSurfaceToSpec n a = Spec.algebraMap K (SurfaceChartRing n a i))
    (hL : cL.ι ≫ signedSurfaceToSpec n (extendCoeffs L a) =
      Spec.algebraMap L (SurfaceChartRing n (extendCoeffs L a) i)) :
    cL.ι ≫ surfaceCoeffSpec n a = Spec.map (CommRingCat.ofHom (chartCoeffMap n a i)) ≫ cK.ι := by
  change ((chartIso n (extendCoeffs L a) cL).hom ≫ surfaceAwayι n (extendCoeffs L a) i) ≫
    surfaceCoeffSpec n a = Spec.map (CommRingCat.ofHom (chartCoeffMap n a i)) ≫
      (chartIso n a cK).hom ≫ surfaceAwayι n a i
  rw [Category.assoc, surfaceAwayι_comp_coeffSpec, ← Category.assoc,
    chartIso_comp_coeffSpec n a cK cL hK hL, Category.assoc]

private theorem surfaceAway_pullback (i : Fin 4) :
    IsPullback (Spec.map (CommRingCat.ofHom (surfaceAwayCoeffMap n a i)))
      (surfaceAwayι n (extendCoeffs L a) i) (surfaceAwayι n a i) (surfaceCoeffSpec n a) := by
  change IsPullback (Spec.map (CommRingCat.ofHom (surfaceAwayCoeffMap n a i)))
    (Proj.awayι (signedSurfaceGrading n (extendCoeffs L a)) (coordClass n (extendCoeffs L a) i)
      (coordClass_mem i) (by decide))
    (Proj.awayι (signedSurfaceGrading n a) (coordClass n a i) (coordClass_mem i) (by decide))
    (Proj.map (surfaceCoeffMap n a) (surfaceCoeffMap_irrelevant n a))
  refine IsOpenImmersion.isPullback _ _ _ _ (surfaceAwayι_comp_coeffSpec n a i) ?_
  rw [Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.map_preimage_basicOpen,
    surfaceCoeffMap_coord]

private def surfaceAwayCover : (signedSurface n a).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (signedSurfaceGrading n a) (coordClass n a)
    (fun i ↦ coordClass_mem i) (fun _ ↦ by decide) (surface_irrelevant_le_span n a)

/-- Coefficient extension makes the signed hypersurface a pullback, transports homogeneous
zero loci, and induces the corresponding scalar extension maps on its affine charts. -/
theorem surface_charts_baseChange
    (chartsK : ∀ i, ChartPresentation n a i)
    (hK : ∀ i, (chartsK i).ι ≫ signedSurfaceToSpec n a =
      Spec.algebraMap K (SurfaceChartRing n a i)) :
    let a' := fun i ↦ Units.map (algebraMap K L).toMonoidHom (a i)
    ∀ (chartsL : ∀ i, ChartPresentation n a' i)
      (_ : ∀ i, (chartsL i).ι ≫ signedSurfaceToSpec n a' =
        Spec.algebraMap L (SurfaceChartRing n a' i)),
      ∃ g : signedSurface n a' ⟶ signedSurface n a,
        IsPullback g (signedSurfaceToSpec n a') (signedSurfaceToSpec n a) (Spec.algebraMap K L) ∧
        (∀ (f : MvPolynomial (Fin 4) K) (b : ℕ), f.IsHomogeneous b →
          g ⁻¹' surfaceZeroLocus n a f = surfaceZeroLocus n a' (f.map (algebraMap K L))) ∧
        ∀ i, ∃ (cL : ChartPresentation n a' i)
            (φ : SurfaceChartRing n a i →+* SurfaceChartRing n a' i),
          (∀ j, φ (Ideal.Quotient.mk _ (X j)) = Ideal.Quotient.mk _ (X j)) ∧
          (∀ b : K, φ (algebraMap K _ b) = algebraMap L _ (algebraMap K L b)) ∧
          cL.ι ≫ g = Spec.map (CommRingCat.ofHom φ) ≫ (chartsK i).ι := by
  dsimp only
  intro chartsL hL
  refine ⟨surfaceCoeffSpec n a, ?_, fun f _ _ ↦ coeffSpec_preimage_zeroLocus n a f,
    fun i ↦ ⟨chartsL i, chartCoeffMap n a i, chartCoeffMap_X n a i,
      chartCoeffMap_algebraMap n a i, chartι_comp_coeffSpec n a _ _ (hK i) (hL i)⟩⟩
  apply Scheme.isPullback_of_openCover _ _ _ _ (surfaceAwayCover n a).openCover
  intro i
  have hAff := isPullback_SpecMap_of_isPushout _ _ _ _ (chartCoeffMap_isPushout (L := L) n a i)
  change IsPullback _ (Spec.algebraMap L (SurfaceChartRing n (extendCoeffs L a) i))
    (Spec.algebraMap K (SurfaceChartRing n a i)) (Spec.algebraMap K L) at hAff
  rw [← hK i, ← hL i] at hAff
  -- Transfer the affine pullback from the presented rings to the two standard Proj opens.
  let eK := chartIso n a (chartsK i)
  let eL := chartIso n (extendCoeffs L a) (chartsL i)
  have hRaw : IsPullback (Spec.map (CommRingCat.ofHom (surfaceAwayCoeffMap n a i)))
      (surfaceAwayι n (extendCoeffs L a) i ≫ signedSurfaceToSpec n (extendCoeffs L a))
      (surfaceAwayι n a i ≫ signedSurfaceToSpec n a) (Spec.algebraMap K L) := by
    refine hAff.of_iso' eL.symm eK.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ (by simp)
    · change eL.inv ≫ Spec.map (CommRingCat.ofHom (chartCoeffMap n a i)) =
        Spec.map (CommRingCat.ofHom (surfaceAwayCoeffMap n a i)) ≫ eK.inv
      rw [Iso.inv_comp_eq, ← Category.assoc]
      change _ = ((chartIso n (extendCoeffs L a) (chartsL i)).hom ≫
        Spec.map (CommRingCat.ofHom (surfaceAwayCoeffMap n a i))) ≫ eK.inv
      rw [chartIso_comp_coeffSpec n a _ _ (hK i) (hL i), Category.assoc]
      simp [eK]
    · change eL.inv ≫ (eL.hom ≫ surfaceAwayι n (extendCoeffs L a) i) ≫
        signedSurfaceToSpec n (extendCoeffs L a) = _
      simp
    · change eK.inv ≫ (eK.hom ≫ surfaceAwayι n a i) ≫ signedSurfaceToSpec n a = _
      simp
  have hOpen := (surfaceAway_pullback (L := L) n a i).flip
  change IsPullback (pullback.snd (surfaceCoeffSpec n a) (surfaceAwayι n a i))
    (pullback.fst (surfaceCoeffSpec n a) (surfaceAwayι n a i) ≫
      signedSurfaceToSpec n (extendCoeffs L a)) (surfaceAwayι n a i ≫ signedSurfaceToSpec n a)
    (Spec.algebraMap K L)
  exact hRaw.of_iso' hOpen.isoPullback.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

end

end AbcDConjecture.Plane
