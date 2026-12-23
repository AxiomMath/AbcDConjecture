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
public import AbcDConjecture.Remarks.Fermat.Threshold.Hyperplane
public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
import AbcDConjecture.Geometry.Plane.Bigness.BirationalField
import AbcDConjecture.Geometry.Plane.Places.FieldOne
import AbcDConjecture.Geometry.Plane.Places.LocalDVR
import AbcDConjecture.Geometry.Plane.Places.Projective
import AbcDConjecture.Geometry.Threshold.ReferenceCharts
import AbcDConjecture.Geometry.Threshold.ReferencePresentation
import AbcDConjecture.Remarks.Fermat.Threshold.CurveDegree.LocalOrder
import AbcDConjecture.Remarks.Fermat.Threshold.ResolutionField
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Geometry.Birational.IsomorphismLocus
import AbcDConjecture.Vojta.Geometry.LineBundle.InvertibleSheaves
import AbcDConjecture.Vojta.Geometry.Numerical.CurveDegree
import AbcDConjecture.Vojta.Geometry.Numerical.CurveCutLengths
import AbcDConjecture.Vojta.Geometry.Numerical.ZeroDivisorDegree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import AbcDConjecture.Vojta.Unbounded.Four.MarkCount
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Sober

/-! # Hyperplane degree on curves on a signed Fermat surface

The zero divisor of a coordinate chosen to be nonzero at the generic point is the pole
bound of the tuple normalized by that coordinate. On each standard chart a generating
coordinate computes the local multiplicity. The closed points of the smooth projective
curve give the normalized places of its function field.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw RegAt atGen atGen_apply)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom
  (lineMap rawMap isUnit_rawMap comp_lineMap comp_rawMap atGen_rawMap)
open AbcDConjecture.Transcendence (LineBundle)
open AbcDConjecture.Vojta.Geometry (spFn spFn_eq mapFn ptFn_comp genericPoint_map)
open AbcDConjecture.Vojta.Geometry.Bridge (sheaf)
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Remarks.Fermat

noncomputable section

variable {K : Type} [Field K] {Y : Scheme.{0}} [IsIntegral Y]
variable (g : Y ⟶ Plane.projectiveSpace K) (i j : Fin 4)

/-- The coordinate section pulled back to the curve, in the tautological presentation. -/
@[expose] public def coordRaw : Raw Y := rawMap g (Threshold.referenceRawCoord K 4 i)

/-- The generic image lies in the standard chart with denominator `Xᵢ`. -/
@[expose] public def HasGenericChart : Prop :=
  g (genericPoint Y) ∈ (Threshold.referenceChart K 4 i).1

/-- Homogeneous coordinates at the generic point, normalized by the `i`-th coordinate. -/
@[expose] public def curveCoordinates : Y.functionField :=
  atGen Y (coordRaw g j) / atGen Y (coordRaw g i)

omit [IsIntegral Y] in
private theorem coordRaw_reg : (lineMap g (Threshold.referenceO1 K 4)).Reg (coordRaw g i) :=
  (Threshold.referenceRawCoord_reg K 4 i).pull g

omit [IsIntegral Y] in
private theorem coordRaw_isUnit (p : Y) :
    IsUnit (coordRaw g i p) ↔ g p ∈ (Threshold.referenceChart K 4 i).1 :=
  (isUnit_rawMap g _ p).trans (Threshold.referenceRawCoord_isUnit K 4 i (g p))

private theorem gen_ne_zero (hi : HasGenericChart g i) : atGen Y (coordRaw g i) ≠ 0 :=
  ((coordRaw_isUnit g i _).mpr hi).ne_zero

/-- The denominator coordinate of the normalized tuple is one. -/
public theorem curveCoordinates_self (hi : HasGenericChart g i) : curveCoordinates g i i = 1 :=
  div_self (gen_ne_zero g i hi)

/-- A point in a standard chart has its generic point in the same chart. -/
public theorem hasGenericChart_of_mem {p : Y} (hp : g p ∈ (Threshold.referenceChart K 4 i).1) :
    HasGenericChart g i :=
  (genericPoint_specializes p).mem_open ((Threshold.referenceChart K 4 i).1.isOpen.preimage
    g.continuous) hp

/-- Pullback along a dominant morphism preserves the generic chart. -/
public theorem hasGenericChart_comp_iff {C : Scheme.{0}} [IsIntegral C]
    (f : Y ⟶ C) [IsDominant f] (v : C ⟶ Plane.projectiveSpace K) :
    HasGenericChart (f ≫ v) i ↔ HasGenericChart v i := by
  change v (f (genericPoint Y)) ∈ _ ↔ _
  rw [genericPoint_map f]
  rfl

/-- The normalized tuple pulls back by the induced map of function fields. -/
public theorem curveCoordinates_comp {C : Scheme.{0}} [IsIntegral C]
    (f : Y ⟶ C) [IsDominant f] (v : C ⟶ Plane.projectiveSpace K) :
    curveCoordinates (f ≫ v) i j = mapFn f (curveCoordinates v i j) := by
  have h (l : Fin 4) : atGen Y (coordRaw (f ≫ v) l) = mapFn f (atGen C (coordRaw v l)) := by
    exact (congrArg (atGen Y) (DFunLike.congr_fun (comp_rawMap f v)
      (Threshold.referenceRawCoord K 4 l))).trans (atGen_rawMap f (coordRaw v l))
  change _ = (mapFn f).hom (curveCoordinates v i j)
  rw [curveCoordinates, curveCoordinates, h, h, map_div₀]

private theorem coordLocal (p : Y) (hi : IsUnit (coordRaw g i p)) :
    ∃ a : Y.presheaf.stalk p, coordRaw g i p * a = coordRaw g j p ∧
      algebraMap (Y.presheaf.stalk p) Y.functionField a = curveCoordinates g i j := by
  let u := LineBundle.unitize (coordRaw g i)
  let s : Raw Y := ↑u⁻¹ * coordRaw g j
  have hu := (coordRaw_reg g i p).unitize hi
  have hs : RegAt Y p s := hu.frame_iff'.mp (coordRaw_reg g j p)
  have hη := hasGenericChart_of_mem g i ((coordRaw_isUnit g i p).mp hi)
  refine ⟨s p, ?_, hs.toFn.trans ?_⟩
  · change coordRaw g i p * (u.inv p * coordRaw g j p) = _
    rw [← LineBundle.unitize_apply hi, ← mul_assoc]
    have h := congrFun u.val_inv p
    change u.val p * u.inv p = 1 at h
    rw [h, one_mul]
  · rw [curveCoordinates, eq_div_iff (gen_ne_zero g i hη), mul_comm]
    have he : atGen Y u.val = atGen Y (coordRaw g i) :=
      LineBundle.unitize_apply ((coordRaw_isUnit g i _).mpr hη)
    rw [← he, ← map_mul]
    exact congrArg (atGen Y) (by change u.val * (u.inv * coordRaw g j) = _; simp)

section Degree

open Vojta.Geometry.Numerical

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
private theorem coefficient_eq_vanishing [Algebra K Y.functionField]
    [IsCurve K Y.functionField] [FinitenessOfSupport.{0, 0} K]
    {p : Y} [IsDiscreteValuationRing (Y.presheaf.stalk p)] (hi : HasGenericChart g i)
    (P : Place K Y.functionField)
    (hP : ∀ z, P.Reg z ↔ z ∈ Set.range (algebraMap (Y.presheaf.stalk p) Y.functionField)) :
    lineDiv K (curveCoordinates g i) P = ((vanishing (coordRaw g i) p).toNat : ℤ) := by
  obtain ⟨j, hj⟩ := Threshold.exists_mem_referenceChart K 4 (g p)
  have hu := (coordRaw_isUnit g j p).mpr hj
  have hjη := gen_ne_zero g j (hasGenericChart_of_mem g j hj)
  have hiη := gen_ne_zero g i hi
  obtain ⟨b, hb, hbg⟩ := coordLocal g j i p hu
  have hb₀ : b ≠ 0 := by
    intro e
    rw [e, map_zero] at hbg
    exact (div_ne_zero hiη hjη) hbg.symm
  have hspan : Ideal.span {coordRaw g i p} = Ideal.span {b} := by
    rw [← hb]
    exact Ideal.span_singleton_mul_left_unit hu b
  rw [vanishing, hspan, length_quotient_eq_order P (AlgebraicGeometry.Scheme.toFn_injective Y p) hP
    hb₀, hbg, curveCoordinates, P.ord_div hiη hjη]
  have hbound (l : Fin 4) : -P.ord (curveCoordinates g i l) ≤
      P.ord (atGen Y (coordRaw g i)) - P.ord (atGen Y (coordRaw g j)) := by
    obtain ⟨c, _, hcg⟩ := coordLocal g j l p hu
    have hreg : P.Reg (curveCoordinates g j l) := (hP _).mpr ⟨c, hcg⟩
    by_cases hl : atGen Y (coordRaw g l) = 0
    · have hbreg : P.Reg (curveCoordinates g j i) := (hP _).mpr ⟨b, hbg⟩
      rw [curveCoordinates, hl, zero_div, P.ord_zero, neg_zero]
      simpa only [Place.Reg, curveCoordinates, P.ord_div hiη hjη] using hbreg
    · rw [Place.Reg, curveCoordinates, P.ord_div hl hjη] at hreg
      rw [curveCoordinates, P.ord_div hl hiη]
      omega
  obtain ⟨l, hl⟩ := exists_neg_ord_eq_lineDiv (curveCoordinates g i) P
  refine le_antisymm (hl ▸ hbound l) ?_
  have h := neg_ord_le_lineDiv (curveCoordinates g i) P j
  rw [curveCoordinates, P.ord_div hjη hiη, neg_sub] at h
  exact h

/-- The degree of the pullback of the tautological line is the degree of the line divisor
of its generic normalized coordinates. A coordinate which vanishes identically contributes
order zero; the denominator coordinate also has order zero and witnesses the same bound. -/
public theorem degree_referenceO1_eq (π : Y ⟶ Spec (.of K)) [Smooth π]
    (hproj : Vojta.Projective π) (hdim : topologicalKrullDim Y = 1) (hi : HasGenericChart g i) :
    letI := (spFn π).toAlgebra
    Vojta.degree (sheaf (lineMap g (Threshold.referenceO1 K 4))) =
      deg (lineDiv K (curveCoordinates g i)) := by
  classical
  let : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  rw [spFn_eq]
  let : Algebra K Y.functionField :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ Y.germToFunctionField ⊤).hom.toAlgebra
  let : IsProper π := Plane.isProper_of_vojta_projective hproj
  let : AbcDConjecture.AlgebraicGeometry.IsProjective π := ⟨hproj⟩
  let : IsCurve K Y.functionField := Plane.isCurve_of_locallyOfFiniteType_dim_one π hdim
  let : DivisorTheory.{0, 0} K := FunctionField.divisorTheory
  obtain ⟨e, he⟩ := Plane.closed_points_equiv_places π hdim (Plane.curve_closed_stalk_dvr π hdim)
  have hn : coordRaw g i ≠ 0 := fun h => gen_ne_zero g i hi (by rw [h, map_zero])
  let D : Divisor K Y.functionField := lineDiv K (curveCoordinates g i)
  let v (p : Y) := (vanishing (coordRaw g i) p).toNat
  let c := fun P : Place K Y.functionField => (e.symm P).val
  let b : Place K Y.functionField ↪ Y := ⟨c, fun P Q h => e.symm.injective (Subtype.ext h)⟩
  have hv (P : Place K Y.functionField) : D P = (v (b P) : ℤ) := by
    let p := e.symm P
    have hreg (z) : P.Reg z ↔ z ∈
        Set.range (algebraMap (Y.presheaf.stalk p.val) Y.functionField) := by
      simpa only [p, Equiv.apply_symm_apply] using he p z
    let := Plane.curve_closed_stalk_dvr π hdim p.val p.property
    exact coefficient_eq_vanishing g i hi P hreg
  rw [degree_eq_zeros π hdim (coordRaw_reg g i) hn, zeros, deg_apply]
  change Int.ofNat (∑ᶠ p, v p) = ∑ P ∈ D.support, D P
  rw [finsum_eq_sum_of_support_subset v (s := D.support.map b)]
  · change (↑(∑ p ∈ D.support.map b, v p) : ℤ) = _
    rw [Nat.cast_sum, Finset.sum_map]
    exact Finset.sum_congr rfl fun P _ => (hv P).symm
  · intro p hp
    have hclosed : IsClosed ({p} : Set Y) :=
      (finiteZeros π hdim.le (coordRaw_reg g i) hn).closed p (support_toNat hp)
    let q := e ⟨p, hclosed⟩
    have hq : b q = p := congrArg Subtype.val (e.symm_apply_apply ⟨p, hclosed⟩)
    refine Finset.mem_map.mpr ⟨q, Finsupp.mem_support_iff.mpr ?_, hq⟩
    rw [hv, hq, Nat.cast_ne_zero]
    exact hp

/-- The same calculation for the native hyperplane sheaf on the signed Fermat surface,
restricted along a morphism from a smooth projective integral curve. -/
public theorem degree_pull_hyperplane_eq (n : ℕ) (a : Fin 4 → Kˣ)
    (u : Y ⟶ Plane.signedSurface n a) (π : Y ⟶ Spec (.of K)) [Smooth π]
    (hproj : Vojta.Projective π) (hdim : topologicalKrullDim Y = 1)
    (hi : HasGenericChart (u ≫ Plane.signedSurfaceι n a) i) :
    letI := (spFn π).toAlgebra
    Vojta.degree ((Scheme.Modules.pullback u).obj (hyperplane n a)) =
      deg (lineDiv K (curveCoordinates (u ≫ Plane.signedSurfaceι n a) i)) := by
  let := (spFn π).toAlgebra
  obtain ⟨e⟩ := Vojta.Geometry.Line.realize_pull
    (lineMap (Plane.signedSurfaceι n a) (Threshold.referenceO1 K 4)) u
  change Vojta.degree ((Scheme.Modules.pullback u).obj
    (sheaf (lineMap (Plane.signedSurfaceι n a) (Threshold.referenceO1 K 4)))) = _
  refine (Vojta.Comparison.degree_iso e).trans ?_
  have hc := DFunLike.congr_fun (comp_lineMap u (Plane.signedSurfaceι n a))
    (Threshold.referenceO1 K 4)
  exact (congrArg (fun L : Line Y => Vojta.degree (sheaf L)) hc.symm).trans
    (degree_referenceO1_eq _ i π hproj hdim hi)

/-- The degree on the smooth resolution can be computed in the original curve's
function field. The original curve need not be smooth. -/
public theorem degree_resolution_hyperplane_eq (n : ℕ) (a : Fin 4 → Kˣ)
    {C : Scheme.{0}} [IsIntegral C] (ι : C ⟶ Plane.signedSurface n a)
    (π : C ⟶ Spec (.of K)) (f : Y ⟶ C) (hf : Vojta.Resolution π ∅ f)
    (hproj : Vojta.Projective π) (hdim : topologicalKrullDim C = 1)
    (hi : HasGenericChart (ι ≫ Plane.signedSurfaceι n a) i) :
    letI := LogDet.fieldScalars π
    Vojta.degree ((Scheme.Modules.pullback (f ≫ ι)).obj (hyperplane n a)) =
      deg (lineDiv K (curveCoordinates (ι ≫ Plane.signedSurfaceι n a) i)) := by
  let : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, trivial⟩⟩
  let : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  let : Algebra K C.functionField := LogDet.fieldScalars π
  let : Algebra K Y.functionField := LogDet.fieldScalars (f ≫ π)
  let : Smooth (f ≫ π) := hf.2.1
  have hbirat : Vojta.Birat f := hf.2.2.2.1
  let : IsDominant f := hbirat.isDominant
  have hdY := (Plane.resolution_krullDim_eq π hproj f hf).trans hdim
  let : IsCurve K C.functionField := Plane.isCurve_of_projective_dim_one π hproj hdim
  let : IsCurve K Y.functionField := Plane.isCurve_of_projective_dim_one (f ≫ π) hf.2.2.1 hdY
  let v := ι ≫ Plane.signedSurfaceι n a
  have hi' : HasGenericChart ((f ≫ ι) ≫ Plane.signedSurfaceι n a) i := by
    rw [Category.assoc]
    exact (hasGenericChart_comp_iff i f v).mpr hi
  have hdeg := degree_pull_hyperplane_eq i n a (f ≫ ι) (f ≫ π) hf.2.2.1 hdY hi'
  rw [spFn_eq] at hdeg
  obtain ⟨e, he⟩ := exists_fieldEquiv_of_birat π hbirat
  have hem : mapFn f = CommRingCat.ofHom e.toRingHom :=
    Spec.map_injective ((cancel_mono (C.fromSpecStalk (genericPoint C))).mp
      ((ptFn_comp f).symm.trans he))
  have hx : curveCoordinates ((f ≫ ι) ≫ Plane.signedSurfaceι n a) i =
      e ∘ curveCoordinates v i := by
    rw [Category.assoc]
    exact funext fun j ↦ (curveCoordinates_comp i j f v).trans (ConcreteCategory.congr_hom hem _)
  exact hdeg.trans ((congrArg (fun x => deg (lineDiv K x)) hx).trans
    (lineDegree_equiv e (curveCoordinates v i)))

end Degree

end

end AbcDConjecture.Remarks.Fermat
