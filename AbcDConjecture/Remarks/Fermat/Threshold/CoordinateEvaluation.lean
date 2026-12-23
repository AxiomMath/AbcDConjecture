/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.LogDet.SchemeData
public import AbcDConjecture.Geometry.Plane.ChartDefs
public import AbcDConjecture.Geometry.Plane.Surface
public import AbcDConjecture.Geometry.Plane.SurfaceCharts
public import AbcDConjecture.Remarks.Fermat.Threshold.CurveDegree
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Topology.Sober
import AbcDConjecture.Geometry.Plane.Adjunction.ChartRatios
import AbcDConjecture.Geometry.Threshold.ReferenceCharts
import AbcDConjecture.Geometry.Threshold.ReferencePresentation
import AbcDConjecture.Remarks.Fermat.Threshold.ChartCoordinates
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Sheaves.Stalks

/-! # Generic coordinates from evaluation in a standard chart

The generic point of an integral scheme mapping to the signed Fermat surface can be
presented by an evaluation of an affine chart ring. The values of its coordinate variables
are precisely the ratios of the pulled-back homogeneous coordinates. This identifies the
affine description with the tuple used to compute the degree of the hyperplane line.
-/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (atGen_apply)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (isUnit_rawMap)
open AbcDConjecture.Plane AbcDConjecture.Plane.Adjunction

namespace AbcDConjecture.Remarks.Fermat

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type} [Field K] {n : ℕ} {a : Fin 4 → Kˣ} {B : Scheme.{0}} [IsIntegral B]
variable (y : B ⟶ signedSurface n a) (j : Fin 4)

local notation "S" => signedSurface n a
local notation "η" => genericPoint B
local notation "U" => chartOpen n a j
local notation "R" => CommRingCat.of (SurfaceChartRing n a j)
local notation "ι" => signedSurfaceι n a

private theorem chart_eval_mem (f : R ⟶ B.functionField)
    (hf : B.fromSpecStalk η ≫ y = Spec.map f ≫ (canonicalChart n a j).ι) : y η ∈ U := by
  let e := chartSpecIso n a j
  let z := IsLocalRing.closedPoint B.functionField
  have he : B.fromSpecStalk η ≫ y = (Spec.map f ≫ e.inv) ≫ (U).ι := by
    rw [Category.assoc, chartSpecIso_inv_comp, hf]
  have hz := congrArg (fun m : Spec B.functionField ⟶ S ↦ m z) he
  change y (B.fromSpecStalk η z) = ((Spec.map f ≫ e.inv) z).val at hz
  rw [Scheme.fromSpecStalk_closedPoint] at hz
  rw [hz]
  exact ((Spec.map f ≫ e.inv) z).property

private theorem chart_eval_germ (f : R ⟶ B.functionField)
    (hf : B.fromSpecStalk η ≫ y = Spec.map f ≫ (canonicalChart n a j).ι)
    (hp : y η ∈ U) (r : {r : Fin 4 // r ≠ j}) :
    y.stalkMap η ((S).presheaf.germ U (y η) hp (chartCoordinate n a j r)) =
      f (Ideal.Quotient.mk _ (MvPolynomial.X r)) := by
  let e := chartSpecIso n a j
  let q := (U).fromSpecStalkOfMem (y η) hp
  have hq : Spec.map (y.stalkMap η) ≫ q = Spec.map f ≫ e.inv := by
    apply (cancel_mono (U).ι).mp
    simp only [Category.assoc, q, Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.SpecMap_stalkMap_fromSpecStalk, e, chartSpecIso_inv_comp, hf]
  let : Algebra K Γ(S, U) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (signedSurfaceToSpec n a).appTop ≫
      (S).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.toAlgebra
  let c : Γ(S, U) ≃ₐ[K] SurfaceChartRing n a j := chartAlgebraIso n a j
  let φ := CommRingCat.ofHom c.symm.toRingEquiv.toRingHom
  have he : (U).toSpecΓ ≫ Spec.map φ = e.hom := by
    have hφ : φ = (Scheme.ΓSpecIso R).inv ≫ e.hom.appTop ≫ (U).topIso.hom :=
      chartAlgebraIso_symm_toRingHom n a j
    rw [Scheme.Opens.toSpecΓ, hφ, Category.assoc, ← Spec.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  have hqΓ : q ≫ (U).toSpecΓ = Spec.map ((S).presheaf.germ U (y η) hp) :=
    Scheme.Opens.fromSpecStalkOfMem_toSpecΓ _ _ _
  have hm : φ ≫ (S).presheaf.germ U (y η) hp ≫ y.stalkMap η = f := by
    apply Spec.map_injective
    calc
      _ = (Spec.map (y.stalkMap η) ≫ q) ≫ (U).toSpecΓ ≫ Spec.map φ := by
        rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, ← Category.assoc q, hqΓ]
      _ = Spec.map f := by rw [hq, he, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hz := ConcreteCategory.congr_hom hm (Ideal.Quotient.mk _ (MvPolynomial.X r))
  change y.stalkMap η ((S).presheaf.germ U (y η) hp
    (c.symm (Ideal.Quotient.mk _ (MvPolynomial.X r)))) = _ at hz
  have hc : c (chartCoordinate n a j r) = Ideal.Quotient.mk _ (MvPolynomial.X r) :=
    chartAlgebraIso_coordinate n a j r
  rw [← hc, AlgEquiv.symm_apply_apply] at hz
  simpa only [hc] using hz

private theorem curveCoordinates_eq_chart_germ (hp : y η ∈ U) (r : Fin 4) :
    curveCoordinates (y ≫ ι) j r =
      y.stalkMap η ((S).presheaf.germ U (y η) hp (chartCoordinate n a j r)) := by
  let T := Proj (projectiveGrading K)
  let i : S ⟶ T := ι
  let V : T.Opens := (Threshold.referenceChart K 4 j).val
  let p := y η
  let t : Γ(T, V) :=
    Threshold.chartLinearSection K 4 j ⟨MvPolynomial.X r, MvPolynomial.isHomogeneous_X K r⟩
  have hV : i p ∈ V := by
    change p ∈ i ⁻¹ᵁ V
    rw [show i ⁻¹ᵁ V = U from chart_preimage n a j]
    exact hp
  have hu : IsUnit (coordRaw (y ≫ ι) j η) :=
    (isUnit_rawMap (y ≫ ι) (Threshold.referenceRawCoord K 4 j) η).mpr
      ((Threshold.referenceRawCoord_isUnit K 4 j (i p)).mpr hV)
  let g := y ≫ i
  let ψ : T.presheaf.stalk (i p) →+* B.functionField := (g.stalkMap η).hom
  have he := congrArg ψ (Threshold.referenceRawCoord_mul_germ K 4 j r (i p) hV)
  have hm := (map_mul ψ (Threshold.referenceRawCoord K 4 j (i p))
    (T.presheaf.germ V (i p) hV t)).symm.trans he
  change coordRaw (y ≫ ι) j η * ψ (T.presheaf.germ V (i p) hV t) = coordRaw (y ≫ ι) r η at hm
  have hl : ψ (T.presheaf.germ V (i p) hV t) =
      y.stalkMap η (i.stalkMap p (T.presheaf.germ V (i p) hV t)) :=
    ConcreteCategory.congr_hom (y.stalkMap_comp i η) _
  have hg (W : (S).Opens) (hle : W ≤ i ⁻¹ᵁ V) (hw : p ∈ W) :
      i.stalkMap p (T.presheaf.germ V (i p) hV t) =
        (S).presheaf.germ W p hw (i.appLE V W hle t) := by
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, ← TopCat.Presheaf.germ_res_apply]
    rfl
  have ht : i.appLE V U (chart_preimage n a j).ge t = chartCoordinate n a j r :=
    pull_chartCoordinate n a j r
  rw [hl, hg U (chart_preimage n a j).ge hp, ht] at hm
  rw [curveCoordinates, atGen_apply, atGen_apply]
  exact (div_eq_iff hu.ne_zero).mpr (hm.symm.trans (mul_comm _ _))

/-- An evaluation of the standard affine chart representing the generic point recovers exactly
its normalized tuple of pulled-back homogeneous coordinates. The morphism to the surface need
not be a closed immersion or be dominant. -/
public theorem curveCoordinates_of_chart_evaluation (x : Fin 4 → B.functionField) (hx : x j = 1) :
    letI := LogDet.fieldScalars (y ≫ signedSurfaceToSpec n a)
    ∀ h : SurfaceChartRing n a j →ₐ[K] B.functionField,
      (∀ r : {r : Fin 4 // r ≠ j}, h (Ideal.Quotient.mk _ (MvPolynomial.X r)) = x r) →
      B.fromSpecStalk η ≫ y = Spec.map (CommRingCat.ofHom h.toRingHom) ≫ (canonicalChart n a j).ι →
      HasGenericChart (y ≫ ι) j ∧ curveCoordinates (y ≫ ι) j = x := by
  let := LogDet.fieldScalars (y ≫ signedSurfaceToSpec n a)
  intro h hh hf
  let f := CommRingCat.ofHom h.toRingHom
  have hp := chart_eval_mem y j f hf
  have hchart : HasGenericChart (y ≫ ι) j := by
    change y η ∈ ι ⁻¹ᵁ (Threshold.referenceChart K 4 j).val
    rw [chart_preimage]
    exact hp
  refine ⟨hchart, funext fun r ↦ ?_⟩
  by_cases hr : r = j
  · subst r
    exact (curveCoordinates_self (y ≫ ι) j hchart).trans hx.symm
  · rw [curveCoordinates_eq_chart_germ y j hp r, chart_eval_germ y j f hf hp ⟨r, hr⟩]
    exact hh ⟨r, hr⟩

end AbcDConjecture.Remarks.Fermat
