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
public import AbcDConjecture.Vojta.Statements
public import Mathlib.LinearAlgebra.Projectivization.Basic
import AbcDConjecture.Geometry.Threshold.CoordinatePoint
import AbcDConjecture.Geometry.Threshold.ProjBaseChange
import AbcDConjecture.Geometry.Threshold.ProjCoefficientMap
import AbcDConjecture.Geometry.Threshold.ProjectivePoints
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Field-valued points on the signed hypersurface -/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open scoped BigOperators

namespace AbcDConjecture.Plane

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {n : ℕ} {a : Fin 4 → Kˣ}

private theorem range_signedSurfaceι : Set.range (signedSurfaceι n a) =
    ProjectiveSpectrum.zeroLocus (projectiveGrading K) {signedPolynomial n a} := by
  let q := signedSurfaceQuotient n a
  have hq : Function.Surjective q.toRingHom := Ideal.Quotient.mk_surjective
  ext p
  change ProjectiveSpectrum (projectiveGrading K) at p
  change (∃ x : ProjectiveSpectrum (signedSurfaceGrading n a),
    ProjectiveSpectrum.comapFun q (signedSurface_irrelevant_le_map n a) x = p) ↔
    p ∈ ProjectiveSpectrum.zeroLocus (projectiveGrading K) {signedPolynomial n a}
  rw [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  constructor
  · rintro ⟨x, rfl⟩
    change q (signedPolynomial n a) ∈ x.asHomogeneousIdeal
    have hz : q (signedPolynomial n a) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [hz]
    exact x.asHomogeneousIdeal.toIdeal.zero_mem
  · intro hp
    let I := p.asHomogeneousIdeal.map q
    have hle : signedSurfaceIdeal n a ≤ p.asHomogeneousIdeal.toIdeal :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp)
    have hcomap : I.comap q = p.asHomogeneousIdeal := by
      apply HomogeneousIdeal.toIdeal_injective
      change (p.asHomogeneousIdeal.toIdeal.map q.toRingHom).comap q.toRingHom = _
      rw [Ideal.comap_map_of_surjective' _ hq, sup_eq_left.mpr]
      change RingHom.ker (Ideal.Quotient.mk (signedSurfaceIdeal n a)) ≤ _
      rwa [Ideal.mk_ker]
    have hprime : I.toIdeal.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hle
    have hirr : ¬ HomogeneousIdeal.irrelevant (signedSurfaceGrading n a) ≤ I := by
      intro h
      apply p.not_irrelevant_le
      rw [← hcomap]
      change (HomogeneousIdeal.irrelevant (projectiveGrading K)).toIdeal ≤ _
      rw [HomogeneousIdeal.toIdeal_irrelevant_le]
      intro d hd x hx
      exact h (HomogeneousIdeal.mem_irrelevant_of_mem _ hd (q.map_mem hx))
    exact ⟨⟨I, hprime, hirr⟩, ProjectiveSpectrum.ext hcomap⟩

private theorem fieldPoint_factors_of_mem_range {X Y : Scheme} (ι : X ⟶ Y)
    [IsClosedImmersion ι] (P : Spec (.of L) ⟶ Y)
    (hP : P (IsLocalRing.closedPoint L) ∈ Set.range ι) :
    ∃ Q : Spec (.of L) ⟶ X, Q ≫ ι = P := by
  obtain ⟨x, hx⟩ := hP
  let r := ι.residueFieldMap x
  have hr : Function.Surjective r.hom := by
    intro z
    obtain ⟨w, rfl⟩ := X.residue_surjective x z
    obtain ⟨v, hv⟩ := ι.stalkMap_surjective x w
    refine ⟨Y.residue (ι x) v, ?_⟩
    rw [← CommRingCat.comp_apply, Scheme.residue_residueFieldMap, CommRingCat.comp_apply, hv]
  let e := RingEquiv.ofBijective r.hom ⟨r.hom.injective, hr⟩
  let rInv : X.residueField x ⟶ Y.residueField (ι x) := CommRingCat.ofHom e.symm.toRingHom
  have he : r ≫ rInv = 𝟙 _ := by
    ext z
    exact e.symm_apply_apply z
  let closed : Spec (.of L) := IsLocalRing.closedPoint L
  change ι x = P closed at hx
  let c := (Y.residueFieldCongr hx).hom
  let φ : Y.residueField (P closed) ⟶ CommRingCat.of L :=
    Scheme.descResidueField (Scheme.stalkClosedPointTo P)
  have hcomp : r ≫ (rInv ≫ c) = c := by rw [← Category.assoc, he, Category.id_comp]
  have hresidue : Spec.map (rInv ≫ c) ≫ X.fromSpecResidueField x ≫ ι =
      Y.fromSpecResidueField (P closed) := by
    rw [← ι.SpecMap_residueFieldMap_fromSpecResidueField, ← Spec.map_comp_assoc]
    change Spec.map (r ≫ (rInv ≫ c)) ≫ Y.fromSpecResidueField (ι x) = _
    rw [hcomp]
    exact Scheme.residueFieldCongr_fromSpecResidueField hx
  refine ⟨Spec.map φ ≫ Spec.map (rInv ≫ c) ≫ X.fromSpecResidueField x, ?_⟩
  rw [Category.assoc, Category.assoc, hresidue]
  exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L Y P

private noncomputable def toAmbientPoint (P : Vojta.Pt (signedSurfaceToSpec n a) L) :
    Vojta.Pt (projectiveSpaceToSpec K) L :=
  ⟨P.val ≫ signedSurfaceι n a, by simpa only [Category.assoc, signedSurfaceToSpec] using P.property⟩

private theorem ambientRange_iff (P : Vojta.Pt (signedSurfaceToSpec n a) L)
    (f : MvPolynomial (Fin 4) K) :
    Set.range (toAmbientPoint P).val ⊆
        ProjectiveSpectrum.zeroLocus (projectiveGrading K) {f} ↔
      Set.range P.val ⊆ surfaceZeroLocus n a f := by
  change Set.range (P.val ≫ signedSurfaceι n a) ⊆
    (ProjectiveSpectrum.zeroLocus (projectiveGrading K) {f} : Set (projectiveSpace K)) ↔ _
  constructor
  · rintro h _ ⟨x, rfl⟩
    exact h ⟨x, rfl⟩
  · rintro h _ ⟨x, rfl⟩
    exact h ⟨x, rfl⟩

private theorem aeval_signedPolynomial (v : Fin 4 → L) :
    aeval v (signedPolynomial n a) = ∑ i, algebraMap K L (a i : K) * v i ^ n := by
  simp [signedPolynomial]

private abbrev coord_mem (i : Fin 4) : X i ∈ projectiveGrading K 1 :=
  MvPolynomial.isHomogeneous_X K i

private noncomputable abbrev ambientRatio (i j : Fin 4) : Away (projectiveGrading K) (X i) :=
  Away.mk _ (coord_mem i) 1 (X j) (coord_mem j)

private theorem ratio_of_ambientFactor {i : Fin 4} (C : ChartPresentation n a i)
    (hC : C.ι ≫ signedSurfaceToSpec n a = Spec.algebraMap K (SurfaceChartRing n a i))
    (P : Vojta.Pt (signedSurfaceToSpec n a) L) (v : Fin 4 → L)
    (u : Away (projectiveGrading K) (X i) →+* L)
    (hu : ∀ j, u (ambientRatio i j) = v j / v i)
    (hQ : (toAmbientPoint P).val = Spec.map (CommRingCat.ofHom u) ≫
      Proj.awayι _ _ (coord_mem i) (by decide)) :
    ∃ h : SurfaceChartRing n a i →ₐ[K] L,
      (∀ j, h (Ideal.Quotient.mk _ (X j)) = v j / v i) ∧
        P.val = Spec.map (CommRingCat.ofHom h.toRingHom) ≫ C.ι := by
  let q := signedSurfaceQuotient n a
  let s := Away.map q (X i)
  let uS := Proj.awayι _ _ (coordClass_mem (n := n) (a := a) i) (by decide)
  let uA := Proj.awayι _ _ (coord_mem (K := K) i) (by decide)
  let m := Spec.map (CommRingCat.ofHom s)
  have hc : m ≫ uA = uS ≫ signedSurfaceι n a :=
    (Proj.awayι_comp_map q (signedSurface_irrelevant_le_map n a) (by decide) _ (coord_mem i)).symm
  have pb := IsOpenImmersion.isPullback m uS uA (signedSurfaceι n a) hc.symm (by
    rw [Proj.opensRange_awayι, Proj.opensRange_awayι, signedSurfaceι, Proj.map_preimage_basicOpen])
  let d := pb.lift (Spec.map (CommRingCat.ofHom u)) P.val hQ.symm
  obtain ⟨r, hr⟩ := Spec.map_surjective d
  have hfst : Spec.map r ≫ m = Spec.map (CommRingCat.ofHom u) :=
    hr ▸ pb.lift_fst _ _ hQ.symm
  have hsnd : Spec.map r ≫ uS = P.val := hr ▸ pb.lift_snd _ _ hQ.symm
  have hru : r.hom.comp s = u := by
    have hh : CommRingCat.ofHom (r.hom.comp s) = CommRingCat.ofHom u := by
      apply Spec.map_injective
      simpa only [CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, Spec.map_comp, m] using hfst
    exact congrArg CommRingCat.Hom.hom hh
  let g := r.hom.comp C.equiv.symm.toRingHom
  have hg : Spec.map (CommRingCat.ofHom g) ≫ C.ι = P.val := by
    have heq : CommRingCat.ofHom C.equiv.toRingHom ≫ CommRingCat.ofHom g = r := by
      ext x
      exact congrArg r.hom (C.equiv.symm_apply_apply x)
    have hchart : Spec.map (CommRingCat.ofHom g) ≫
        Spec.map (CommRingCat.ofHom C.equiv.toRingHom) ≫ uS = Spec.map r ≫ uS := by
      rw [← Spec.map_comp_assoc, heq]
    exact hchart.trans hsnd
  have halg : CommRingCat.ofHom (algebraMap K (SurfaceChartRing n a i)) ≫
      CommRingCat.ofHom g = CommRingCat.ofHom (algebraMap K L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← Spec.algebraMap, ← hC, ← Category.assoc, hg]
    exact P.property
  let h : SurfaceChartRing n a i →ₐ[K] L :=
    ⟨g, fun c => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom halg) c⟩
  refine ⟨h, fun j => ?_, hg.symm⟩
  change g (Ideal.Quotient.mk _ (X j)) = _
  rw [← C.ratio j]
  change r.hom (C.equiv.symm (C.equiv (chartRatio n a i j))) = _
  rw [C.equiv.symm_apply_apply]
  have hs : s (ambientRatio i j) = chartRatio n a i j := by
    rw [chartRatio_eq_mk]
    exact Away.map_mk q _ _ 1 _ _
  rw [← hs]
  exact (DFunLike.congr_fun hru (ambientRatio i j)).trans (hu j)

/-- Restrict the ambient projective point correspondence to the signed equation.
The ambient correspondence is supplied with its homogeneous vanishing and chart evaluations. -/
theorem surface_charts_points_of_ambient
    (charts : ∀ i, ChartPresentation n a i)
    (hbase : ∀ i, (charts i).ι ≫ signedSurfaceToSpec n a =
      Spec.algebraMap K (SurfaceChartRing n a i))
    (E : Vojta.Pt (projectiveSpaceToSpec K) L ≃ Projectivization L (Fin 4 → L))
    (hzero : ∀ (Q : Vojta.Pt (projectiveSpaceToSpec K) L) (v : Fin 4 → L) (hv : v ≠ 0),
      Projectivization.mk L v hv = E Q →
      ∀ (f : MvPolynomial (Fin 4) K) (b : ℕ), f.IsHomogeneous b →
        (Set.range Q.val ⊆ ProjectiveSpectrum.zeroLocus (projectiveGrading K) {f} ↔
          aeval v f = 0))
    (hratio : ∀ (Q : Vojta.Pt (projectiveSpaceToSpec K) L) (v : Fin 4 → L) (hv : v ≠ 0),
      Projectivization.mk L v hv = E Q → ∀ i, v i ≠ 0 →
      ∃ u : Away (projectiveGrading K) (X i) →+* L,
        (∀ j, u (Away.mk _ (MvPolynomial.isHomogeneous_X K i) 1 (X j)
          (MvPolynomial.isHomogeneous_X K j)) = v j / v i) ∧
        Q.val = Spec.map (CommRingCat.ofHom u) ≫
          Proj.awayι _ _ (MvPolynomial.isHomogeneous_X K i) (by decide)) :
    ∃ e : Vojta.Pt (signedSurfaceToSpec n a) L ≃
      {p : Projectivization L (Fin 4 → L) // ∃ (v : Fin 4 → L) (hv : v ≠ 0),
        Projectivization.mk L v hv = p ∧ ∑ i, algebraMap K L (a i : K) * v i ^ n = 0},
      ∀ (P : Vojta.Pt (signedSurfaceToSpec n a) L) (v : Fin 4 → L) (hv : v ≠ 0),
        Projectivization.mk L v hv = (e P).val →
        (∀ (f : MvPolynomial (Fin 4) K) (b : ℕ), f.IsHomogeneous b →
          (Set.range P.val ⊆ surfaceZeroLocus n a f ↔ aeval v f = 0)) ∧
        ∀ i, v i ≠ 0 → ∃ h : SurfaceChartRing n a i →ₐ[K] L,
          (∀ j, h (Ideal.Quotient.mk _ (X j)) = v j / v i) ∧
            P.val = Spec.map (CommRingCat.ofHom h.toRingHom) ≫ (charts i).ι := by
  classical
  have hsolution (P : Vojta.Pt (signedSurfaceToSpec n a) L) :
      ∃ (v : Fin 4 → L) (hv : v ≠ 0), Projectivization.mk L v hv = E (toAmbientPoint P) ∧
        ∑ i, algebraMap K L (a i : K) * v i ^ n = 0 := by
    let p := E (toAmbientPoint P)
    refine ⟨p.rep, p.rep_nonzero, p.mk_rep, ?_⟩
    rw [← aeval_signedPolynomial, ← hzero _ _ _ p.mk_rep _ n (signedPolynomial_mem n a),
      ← range_signedSurfaceι]
    rintro _ ⟨x, rfl⟩
    exact ⟨P.val x, rfl⟩
  let F := fun P => (⟨E (toAmbientPoint P), hsolution P⟩ :
    {p : Projectivization L (Fin 4 → L) // ∃ (v : Fin 4 → L) (hv : v ≠ 0),
      Projectivization.mk L v hv = p ∧ ∑ i, algebraMap K L (a i : K) * v i ^ n = 0})
  have hF : Function.Bijective F := by
    constructor
    · intro P P' h
      have he := E.injective (congrArg Subtype.val h)
      apply Subtype.ext
      exact (cancel_mono (signedSurfaceι n a)).mp (congrArg Subtype.val he)
    · rintro ⟨p, v, hv, hrep, hsol⟩
      let Q := E.symm p
      have hrep' : Projectivization.mk L v hv = E Q := hrep.trans (E.apply_symm_apply p).symm
      have hQ : Set.range Q.val ⊆ Set.range (signedSurfaceι n a) := by
        rw [range_signedSurfaceι]
        apply (hzero _ _ _ hrep' _ n (signedPolynomial_mem n a)).mpr
        rwa [aeval_signedPolynomial]
      obtain ⟨P, hP⟩ := fieldPoint_factors_of_mem_range (signedSurfaceι n a) Q.val
        (hQ ⟨_, rfl⟩)
      have hPbase : P ≫ signedSurfaceToSpec n a = Spec.algebraMap K L := by
        rw [signedSurfaceToSpec, ← Category.assoc, hP]
        exact Q.property
      have hPQ : toAmbientPoint ⟨P, hPbase⟩ = Q := Subtype.ext hP
      exact ⟨⟨P, hPbase⟩, Subtype.ext ((congrArg E hPQ).trans (E.apply_symm_apply p))⟩
  refine ⟨Equiv.ofBijective F hF, fun P v hv h => ⟨?_, ?_⟩⟩
  · intro f b hf
    exact (ambientRange_iff P f).symm.trans (hzero _ _ _ h _ _ hf)
  · intro i hi
    have h' : Projectivization.mk L v hv = E (toAmbientPoint P) := h
    obtain ⟨u, hu, hQ⟩ := hratio (toAmbientPoint P) v hv h' i hi
    exact ratio_of_ambientFactor (charts i) (hbase i) P v u hu hQ

private theorem fieldPoint_range_subset {X : Scheme} (Q : Spec (.of L) ⟶ X) (s : Set X) :
    Set.range Q ⊆ s ↔ Q (IsLocalRing.closedPoint L) ∈ s := by
  constructor
  · intro h
    exact h ⟨_, rfl⟩
  · rintro h _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint L)]

private noncomputable def pointEquivOfBaseChange
    (q : projectiveSpace L ⟶ projectiveSpace K)
    (hq : IsPullback q (projectiveSpaceToSpec L) (projectiveSpaceToSpec K)
      (Spec.algebraMap K L)) :
    Vojta.Pt (projectiveSpaceToSpec L) L ≃ Vojta.Pt (projectiveSpaceToSpec K) L where
  toFun Q := ⟨Q.val ≫ q, by
    rw [Category.assoc, hq.w, ← Category.assoc, Q.property]
    simp [Spec.algebraMap]⟩
  invFun P :=
    ⟨hq.lift P.val (𝟙 _) (by simpa using P.property), by simp [Spec.algebraMap]⟩
  left_inv Q := by
    apply Subtype.ext
    apply hq.hom_ext
    · simp
    · simpa [Spec.algebraMap] using Q.property.symm
  right_inv P := by
    apply Subtype.ext
    simp

/-- Transport a rational-point correspondence through an ambient Cartesian coefficient change,
using the chart evaluations of the rational points after composition with the coefficient map. -/
theorem ambient_points_of_base_change
    (q : projectiveSpace L ⟶ projectiveSpace K)
    (hq : IsPullback q (projectiveSpaceToSpec L) (projectiveSpaceToSpec K)
      (Spec.algebraMap K L))
    (hqzero : ∀ f : MvPolynomial (Fin 4) K,
      q ⁻¹' ProjectiveSpectrum.zeroLocus (projectiveGrading K) {f} =
        ProjectiveSpectrum.zeroLocus (projectiveGrading L) {f.map (algebraMap K L)})
    (e : Projectivization L (Fin 4 → L) ≃ Vojta.Pt (projectiveSpaceToSpec L) L)
    (ezero : ∀ (v : Fin 4 → L) (hv : v ≠ 0) (b : ℕ) (f : MvPolynomial (Fin 4) L),
      f.IsHomogeneous b → ((e (Projectivization.mk L v hv)).val (IsLocalRing.closedPoint L) ∈
        ProjectiveSpectrum.zeroLocus (projectiveGrading L) {f} ↔ eval v f = 0))
    (echart : ∀ (v : Fin 4 → L) (hv : v ≠ 0) (i : Fin 4), v i ≠ 0 →
      ∃ u : Away (projectiveGrading K) (X i) →+* L,
        (∀ j, u (Away.mk _ (MvPolynomial.isHomogeneous_X K i) 1 (X j)
          (MvPolynomial.isHomogeneous_X K j)) = v j / v i) ∧
        (e (Projectivization.mk L v hv)).val ≫ q = Spec.map (CommRingCat.ofHom u) ≫
          Proj.awayι _ _ (MvPolynomial.isHomogeneous_X K i) (by decide)) :
    ∃ E : Vojta.Pt (projectiveSpaceToSpec K) L ≃ Projectivization L (Fin 4 → L),
      (∀ (Q : Vojta.Pt (projectiveSpaceToSpec K) L) (v : Fin 4 → L) (hv : v ≠ 0),
        Projectivization.mk L v hv = E Q →
        ∀ (f : MvPolynomial (Fin 4) K) (b : ℕ), f.IsHomogeneous b →
          (Set.range Q.val ⊆ ProjectiveSpectrum.zeroLocus (projectiveGrading K) {f} ↔
            aeval v f = 0)) ∧
      ∀ (Q : Vojta.Pt (projectiveSpaceToSpec K) L) (v : Fin 4 → L) (hv : v ≠ 0),
        Projectivization.mk L v hv = E Q → ∀ i, v i ≠ 0 →
        ∃ u : Away (projectiveGrading K) (X i) →+* L,
          (∀ j, u (Away.mk _ (MvPolynomial.isHomogeneous_X K i) 1 (X j)
            (MvPolynomial.isHomogeneous_X K j)) = v j / v i) ∧
          Q.val = Spec.map (CommRingCat.ofHom u) ≫
            Proj.awayι _ _ (MvPolynomial.isHomogeneous_X K i) (by decide) := by
  let E := (e.trans (pointEquivOfBaseChange q hq)).symm
  have hval (Q : Vojta.Pt (projectiveSpaceToSpec K) L) (v : Fin 4 → L) (hv : v ≠ 0)
      (h : Projectivization.mk L v hv = E Q) :
      Q.val = (e (Projectivization.mk L v hv)).val ≫ q := by
    have he := congrArg E.symm h
    rw [E.symm_apply_apply] at he
    exact (congrArg Subtype.val he).symm
  refine ⟨E, ?_, ?_⟩
  · intro Q v hv h f b hf
    let Z : Set (projectiveSpace K) := ProjectiveSpectrum.zeroLocus (projectiveGrading K) {f}
    let fL := f.map (algebraMap K L)
    let ZL : Set (projectiveSpace L) := ProjectiveSpectrum.zeroLocus (projectiveGrading L) {fL}
    let R := (e (Projectivization.mk L v hv)).val
    let t : Spec (.of L) := IsLocalRing.closedPoint L
    have hZ : q ⁻¹' Z = ZL := hqzero f
    have htest : R t ∈ ZL ↔ eval v fL = 0 := ezero v hv b fL (hf.map _)
    have heval : eval v fL = aeval v f := by
      change eval v (f.map (algebraMap K L)) = aeval v f
      rw [eval_map, aeval_def]
    change Set.range Q.val ⊆ Z ↔ aeval v f = 0
    calc
      Set.range Q.val ⊆ Z ↔ Set.range (R ≫ q) ⊆ Z := by rw [hval Q v hv h]
      _ ↔ (R ≫ q) t ∈ Z := fieldPoint_range_subset (R ≫ q) Z
      _ ↔ R t ∈ q ⁻¹' Z := Iff.rfl
      _ ↔ R t ∈ ZL := by rw [hZ]
      _ ↔ eval v fL = 0 := htest
      _ ↔ aeval v f = 0 := by rw [heval]
  · intro Q v hv h i hi
    rw [hval Q v hv h]
    exact echart v hv i hi

open Threshold.ProjCoefficientChange in
/-- Field-valued points of the signed surface are projectivized solutions, with ratios in every
nonvanishing chart and homogeneous equations tested by evaluation. -/
theorem surface_charts_points (charts : ∀ i, ChartPresentation n a i)
    (hbase : ∀ i, (charts i).ι ≫ signedSurfaceToSpec n a =
      Spec.algebraMap K (SurfaceChartRing n a i)) :
    ∃ e : Vojta.Pt (signedSurfaceToSpec n a) L ≃
      {p : Projectivization L (Fin 4 → L) // ∃ (v : Fin 4 → L) (hv : v ≠ 0),
        Projectivization.mk L v hv = p ∧ ∑ i, algebraMap K L (a i : K) * v i ^ n = 0},
      ∀ (P : Vojta.Pt (signedSurfaceToSpec n a) L) (v : Fin 4 → L) (hv : v ≠ 0),
        Projectivization.mk L v hv = (e P).val →
        (∀ (f : MvPolynomial (Fin 4) K) (b : ℕ), f.IsHomogeneous b →
          (Set.range P.val ⊆ surfaceZeroLocus n a f ↔ aeval v f = 0)) ∧
        ∀ i, v i ≠ 0 → ∃ h : SurfaceChartRing n a i →ₐ[K] L,
          (∀ j, h (Ideal.Quotient.mk _ (X j)) = v j / v i) ∧
            P.val = Spec.map (CommRingCat.ofHom h.toRingHom) ≫ (charts i).ι := by
  let φ := algebraMap K L
  let q : projectiveSpace L ⟶ projectiveSpace K := Proj.map (gradedMap φ) (irrelevant_le_map φ)
  let e : Projectivization L (Fin 4 → L) ≃ Vojta.Pt (projectiveSpaceToSpec L) L :=
    Threshold.projectivePointEquiv L 4
  have hchart (v : Fin 4 → L) (hv : v ≠ 0) (i : Fin 4) (hi : v i ≠ 0) :
      ∃ u : Away (projectiveGrading K) (X i) →+* L,
        (∀ j, u (ambientRatio i j) = v j / v i) ∧
        (e (Projectivization.mk L v hv)).val ≫ q = Spec.map (CommRingCat.ofHom u) ≫
          Proj.awayι _ _ (coord_mem i) (by decide) := by
    let u := Threshold.coordinateEval φ v i hi.isUnit
    have hpoint : (e (Projectivization.mk L v hv)).val ≫ q =
        Threshold.coordinatePoint φ v i hi.isUnit := by
      change (Threshold.projectivePointEquiv L 4 (Projectivization.mk L v hv)).val ≫
        Proj.map (gradedMap φ) (irrelevant_le_map φ) = _
      rw [Threshold.projectivePointEquiv_mk v hv i hi]
      change Threshold.coordinatePoint (RingHom.id L) v i hi.isUnit ≫
        Proj.map (gradedMap φ) (irrelevant_le_map φ) = _
      rw [Threshold.coordinatePoint_comp_projMap, RingHom.id_comp]
    refine ⟨u, ?_, hpoint⟩
    intro j
    apply (eq_div_iff hi).mpr
    have hf : ambientRatio (K := K) i j = Threshold.chartRatio K i j := by
      apply HomogeneousLocalization.val_injective (Submonoid.powers (X i))
      simp only [ambientRatio, Threshold.chartRatio, Away.val_mk, val_mk, pow_one]
    rw [hf]
    exact Threshold.coordinateEval_chartRatio φ v i j hi.isUnit
  obtain ⟨E, hzero, hratio⟩ := ambient_points_of_base_change q
    (Threshold.proj_map_isPullback (Fin 4) φ) (preimage_zeroLocus φ) e
    (fun v hv _ _ hf => Threshold.projectivePointEquiv_mem_zeroLocus v hv hf) hchart
  exact surface_charts_points_of_ambient charts hbase E hzero hratio

end AbcDConjecture.Plane
