/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Vojta.Statements
public import Mathlib.Data.Finset.Lattice.Fold
import AbcDConjecture.Arithmetic.RationalWeights
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Geometry.Threshold.ReferenceCharts
import AbcDConjecture.Geometry.Threshold.ReferencePresentation
import AbcDConjecture.Transcendence.Arith.AlgHeight.Basic
import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
import AbcDConjecture.Transcendence.Arith.AlgHeight.Operations
import AbcDConjecture.Transcendence.Geo.Point.Basic
import AbcDConjecture.Transcendence.Geo.Point.Local
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Proj.Tautological
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Vojta.Comparison.Arithmetic
import AbcDConjecture.Vojta.Comparison.Counting
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Geometry.AlgebraicPoint.FieldOfDefinition
import AbcDConjecture.Vojta.Geometry.Height.Center
import AbcDConjecture.Vojta.Geometry.Height.HeightAndCounting
import AbcDConjecture.Vojta.Geometry.Height.LinearSystems
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # The maximum height on projective zero-sum coordinates -/

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open AbcDConjecture.AlgebraicGeometry.Scheme (Raw pt)

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Vojta.FieldOfDefinition.num

private theorem rat_tuple_height {n : ℕ} {x : Fin (n + 1) → ℤ}
    (hx : IsPrimitiveRelation Finset.univ x) :
    Transcendence.Arith.projectiveHeight (fun i ↦ (x i : ℚ)) =
      Real.log (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) := by
  rw [Transcendence.Arith.projectiveHeight_eq (Set.finite_range _)]
  exact Vojta.Unbounded.tupleHeight_intCast_eq_log_sup_natAbs x hx.2.2

private theorem full_tuple_height {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {n : ℕ} {x : Fin (n + 1) → ℤ}
    (hx : IsPrimitiveRelation Finset.univ x) {a : F} (ha : a ≠ 0)
    (z : Fin (n + 1) → F) (hz : ∀ i, z i = a * (x i : F)) :
    Transcendence.Arith.projectiveHeight z =
      Real.log (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) := by
  rw [funext hz, Transcendence.Arith.projectiveHeight_mul (Set.finite_range _) ha]
  have h : (fun i ↦ (x i : F)) = fun i ↦ (Rat.castHom F) (x i : ℚ) := by
    funext i
    simp
  rw [h, Transcendence.Arith.projectiveHeight_map, rat_tuple_height hx]

section Chart

variable {n : ℕ}

local notation "A" => homogeneousSubmodule (Fin n) ℚ
local notation "P" => Proj A

private noncomputable def coordinateForm (j : Fin n) : A 1 := ⟨X j, isHomogeneous_X ℚ j⟩

private noncomputable def scaledCoordinateForm (c : ℚ) (j : Fin n) : A 1 :=
  ⟨C c * X j, (mem_homogeneousSubmodule 1 _).mpr (by
    simpa only [pow_one] using isHomogeneous_C_mul_X_pow c j 1)⟩

private noncomputable def chartConstants (i : Fin n) : ℚ →+* Γ(P, referenceChart ℚ n i) :=
  (Proj.awayToSection A (X i)).hom.comp
    ((algebraMap (A 0) (Away A (X i))).comp (algebraMap ℚ (A 0)))

private theorem chartLinearSection_scaled (i j : Fin n) (c : ℚ) :
    chartLinearSection ℚ n i (scaledCoordinateForm c j) =
      chartConstants i c * chartLinearSection ℚ n i (coordinateForm j) := by
  let e := (Proj.awayToSection A (X i)).hom
  change e (chartLinearFraction ℚ n i (scaledCoordinateForm c j)) =
    e (algebraMap (A 0) (Away A (X i)) (algebraMap ℚ (A 0) c)) *
      e (chartLinearFraction ℚ n i (coordinateForm j))
  rw [← map_mul]
  congr 1
  apply val_injective
  let S := Localization.Away (X i : MvPolynomial (Fin n) ℚ)
  let d : Submonoid.powers (X i : MvPolynomial (Fin n) ℚ) := ⟨X i, Submonoid.mem_powers _⟩
  simp only [val_mul, chartLinearFraction, val_mk, Localization.mk_eq_mk']
  change IsLocalization.mk' S (C c * X j) d =
    algebraMap (Away A (X i)) S (algebraMap (A 0) (Away A (X i)) (algebraMap ℚ (A 0) c)) *
      IsLocalization.mk' S (X j) d
  rw [← IsScalarTower.algebraMap_apply (A 0) (Away A (X i)) S,
    IsScalarTower.algebraMap_apply (A 0) (MvPolynomial (Fin n) ℚ) S,
    SetLike.GradeZero.algebraMap_apply, SetLike.GradeZero.coe_algebraMap,
    IsLocalization.mul_mk'_eq_mk'_of_mul]
  rfl

private noncomputable def chartValues {F : Type} [Field F] (p : Spec (.of F) ⟶ P)
    (i : Fin n) (hi : p (IsLocalRing.closedPoint F) ∈ (referenceChart ℚ n i).1) :
    Γ(P, referenceChart ℚ n i) →+* F :=
  ((Proj A).presheaf.germ _ _ hi ≫ Scheme.stalkClosedPointTo p).hom

private theorem chartValues_constants {F : Type} [Field F] [CharZero F]
    (p : Spec (.of F) ⟶ P) (i : Fin n)
    (hi : p (IsLocalRing.closedPoint F) ∈ (referenceChart ℚ n i).1) (c : ℚ) :
    chartValues p i hi (chartConstants i c) = (c : F) :=
  eq_ratCast ((chartValues p i hi).comp (chartConstants i)) c

private theorem chartValues_eq_zero {F : Type} [Field F] (p : Spec (.of F) ⟶ P)
    (i : Fin n) (hi : p (IsLocalRing.closedPoint F) ∈ (referenceChart ℚ n i).1)
    (f : A 1) (hf : p (IsLocalRing.closedPoint F) ∈ ProjectiveSpectrum.zeroLocus A {f.val}) :
    chartValues p i hi (chartLinearSection ℚ n i f) = 0 := by
  by_contra h
  have hunit : IsUnit (chartValues p i hi (chartLinearSection ℚ n i f)) := isUnit_iff_ne_zero.mpr h
  have := (isUnit_map_iff (Scheme.stalkClosedPointTo p).hom _).mp hunit
  exact ((ProjectiveSpectrum.basicOpen_eq_zeroLocus_compl A f.val).le
    ((isUnit_germ_chartLinearSection ℚ n i f _ hi).mp this)) hf

private noncomputable def chartTuple {F : Type} [Field F] (p : Spec (.of F) ⟶ P)
    (i : Fin n) (hi : p (IsLocalRing.closedPoint F) ∈ (referenceChart ℚ n i).1) :
    Fin (n + 1) → F :=
  Fin.cons (chartValues p i hi (referenceEquation ℚ n i))
    (fun j ↦ chartValues p i hi (chartLinearSection ℚ n i (coordinateForm j)))

private theorem chartTuple_zero {F : Type} [Field F] (p : Spec (.of F) ⟶ P)
    (i : Fin n) (hi : p (IsLocalRing.closedPoint F) ∈ (referenceChart ℚ n i).1) :
    chartTuple p i hi 0 = -(∑ j : Fin n, chartTuple p i hi j.succ) := by
  have hform : referenceForm ℚ n = -(∑ j, coordinateForm j) := by
    apply Subtype.ext
    change -(∑ j : Fin n, X j) = (A 1).subtype (-(∑ j, coordinateForm j))
    rw [map_neg, map_sum]
    rfl
  change chartValues p i hi (chartLinearSection ℚ n i (referenceForm ℚ n)) = _
  rw [hform, map_neg, map_sum, map_neg, map_sum]
  rfl

private theorem chartTuple_eq_of_minors {F : Type} [Field F] [CharZero F]
    (p : Spec (.of F) ⟶ P) (i : Fin n)
    (hi : p (IsLocalRing.closedPoint F) ∈ (referenceChart ℚ n i).1)
    (x : Fin (n + 1) → ℤ) (hx : IsPrimitiveRelation Finset.univ x)
    (hmin : ∀ i j : Fin n, p (IsLocalRing.closedPoint _) ∈
      ProjectiveSpectrum.zeroLocus A {C (x i.succ : ℚ) * X j - C (x j.succ : ℚ) * X i}) :
    ∀ j, chartTuple p i hi j = (x i.succ : F)⁻¹ * (x j : F) := by
  have hne : (x i.succ : F) ≠ 0 := Int.cast_ne_zero.mpr (hx.1 _ (Finset.mem_univ _))
  have hs (j : Fin n) : chartTuple p i hi j.succ = (x i.succ : F)⁻¹ * (x j.succ : F) := by
    let f := scaledCoordinateForm (x i.succ : ℚ) j - scaledCoordinateForm (x j.succ : ℚ) i
    have h := chartValues_eq_zero p i hi f (hmin i j)
    simp only [f, map_sub, chartLinearSection_scaled, map_mul, chartValues_constants,
      Rat.cast_intCast, show chartLinearSection ℚ n i (coordinateForm i) = 1 from
        chartLinearSection_self ℚ n i, mul_one, sub_eq_zero] at h
    change chartValues p i hi (chartLinearSection ℚ n i (coordinateForm j)) = _
    rw [← h, inv_mul_cancel_left₀ hne]
  refine Fin.cases ?_ hs
  have hsum : -(∑ j : Fin n, (x j.succ : F)) = (x 0 : F) := by
    have h : (∑ j : Fin (n + 1), (x j : F)) = 0 := by exact_mod_cast hx.2.1
    rw [Fin.sum_univ_succ] at h
    exact neg_eq_iff_add_eq_zero.mpr (by simpa only [add_comm] using h)
  rw [chartTuple_zero, ← hsum, mul_neg, Finset.mul_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ hs j)

private noncomputable def fullRawTuple {Y : Scheme.{0}} (s : Fin n → Raw Y) :
    Fin (n + 1) → Raw Y :=
  Fin.cons (-(∑ j, s j)) s

/-- Evaluating all the coordinate sections in a given stalk gives the chart tuple up to the
value of the section trivializing that chart. -/
private theorem fullRawTuple_eval {F : Type} [Field F] (p : pt P F) (s : Fin n → Raw P)
    (i : Fin n) (hi : p.support ∈ (referenceChart ℚ n i).1)
    (hframe : ∀ j, s i p.support * (Proj A).presheaf.germ _ p.support hi
      (chartLinearSection ℚ n i (coordinateForm j)) = s j p.support) :
    (fun j ↦ p.eval (fullRawTuple s j)) = fun j ↦ p.eval (s i) * chartTuple p.hom i hi j := by
  have h (j : Fin n) : p.eval (s j) = p.eval (s i) * chartTuple p.hom i hi j.succ := by
    change p.evalOs (s j p.support) = p.evalOs (s i p.support) *
      p.evalOs ((Proj A).presheaf.germ _ p.support hi (chartLinearSection ℚ n i (coordinateForm j)))
    rw [← map_mul, hframe j]
  funext j
  refine Fin.cases ?_ h j
  rw [chartTuple_zero p.hom i hi, mul_neg, Finset.mul_sum]
  change p.eval (-(∑ j, s j)) = -(∑ j : Fin n, p.eval (s i) * chartTuple p.hom i hi j.succ)
  rw [map_neg, map_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ h j)

private theorem fullRawTuple_height {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (p : pt P F) (s : Fin n → Raw P) (i : Fin n) (hi : p.support ∈ (referenceChart ℚ n i).1)
    (hu : IsUnit (s i p.support))
    (hframe : ∀ j, s i p.support * (Proj A).presheaf.germ _ p.support hi
      (chartLinearSection ℚ n i (coordinateForm j)) = s j p.support)
    (x : Fin (n + 1) → ℤ) (hx : IsPrimitiveRelation Finset.univ x)
    (hmin : ∀ i j : Fin n, p.support ∈ ProjectiveSpectrum.zeroLocus A
      {C (x i.succ : ℚ) * X j - C (x j.succ : ℚ) * X i}) :
    Transcendence.Arith.projectiveHeight (fun j ↦ p.eval (fullRawTuple s j)) =
      Real.log (Finset.univ.sup fun j ↦ (x j).natAbs : ℕ) := by
  rw [fullRawTuple_eval p s i hi hframe, Transcendence.Arith.projectiveHeight_mul
    (Set.finite_range _) (show p.eval (s i) ≠ 0 from (hu.map p.evalOs).ne_zero)]
  exact full_tuple_height hx (inv_ne_zero (Int.cast_ne_zero.mpr (hx.1 _ (Finset.mem_univ _)))) _
    (chartTuple_eq_of_minors p.hom i hi x hx hmin)

private theorem fullRawTuple_generates (R : Type) [CommRing R] :
    (referenceO1 R n).Generates (fullRawTuple (referenceRawCoord R n)) := by
  refine ⟨?_, ?_⟩
  · refine Fin.cases (fun z ↦ ?_) (referenceRawCoord_reg R n)
    change (referenceO1 R n).RegAt z (-(∑ j, referenceRawCoord R n j))
    exact Transcendence.LineBundle.RegAt.neg
      (Transcendence.LineBundle.regAt_sum fun j _ ↦ referenceRawCoord_reg R n j z)
  · intro z
    obtain ⟨i, hi⟩ := exists_mem_referenceChart R n z
    exact ⟨i.succ, (referenceRawCoord_isUnit R n i z).mpr hi⟩

private noncomputable def coordinateRawHeight {F : Type} [Field F] [CharZero F] (p : pt P F) : ℝ :=
  Transcendence.Arith.projectiveHeight (fun j ↦ p.eval (fullRawTuple (referenceRawCoord ℚ n) j))

private theorem coordinateRawHeight_map {F E : Type} [Field F] [Field E] [CharZero F] [CharZero E]
    (p : pt P F) (f : F →+* E) : coordinateRawHeight (p.map f) = coordinateRawHeight p := by
  simp only [coordinateRawHeight, AbcDConjecture.AlgebraicGeometry.Scheme.pt.eval_map,
    Transcendence.Arith.projectiveHeight_map]

private theorem coordinateRawHeight_desc (p : Vojta.AlgPt (projection ℚ n))
    (D : Vojta.FieldOfDefinition p) :
    coordinateRawHeight (⟨p.val⟩ : pt P (AlgebraicClosure ℚ)) =
      coordinateRawHeight (⟨D.desc.val⟩ : pt P D.F) := by
  rw [← coordinateRawHeight_map _ D.F.val.toRingHom]
  exact congrArg coordinateRawHeight (pt.ext D.extends_eq.symm)

private theorem coordinateRawHeight_eq {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (p : pt P F) (x : Fin (n + 1) → ℤ) (hx : IsPrimitiveRelation Finset.univ x)
    (hmin : ∀ i j : Fin n, p.support ∈ ProjectiveSpectrum.zeroLocus A
      {C (x i.succ : ℚ) * X j - C (x j.succ : ℚ) * X i}) :
    coordinateRawHeight p = Real.log (Finset.univ.sup fun j ↦ (x j).natAbs : ℕ) := by
  obtain ⟨i, hi⟩ := exists_mem_referenceChart ℚ n p.support
  exact fullRawTuple_height p (referenceRawCoord ℚ n) i hi
    ((referenceRawCoord_isUnit ℚ n i p.support).mpr hi)
    (fun j ↦ referenceRawCoord_mul_germ ℚ n i j p.support hi) x hx hmin

end Chart

/-- A Weil height for the reference line that is exactly the log of the maximum on every
primitive rational tuple. The full `n + 1` coordinates enter this maximum. -/
public theorem coordinate_height (n : ℕ) (hn : 2 ≤ n)
    (H : (Proj (homogeneousSubmodule (Fin n) ℚ)).Modules)
    (hH : Vojta.LineOf (referenceDivisor ℚ n) H) :
    ∃ h : Vojta.AlgPt (projection ℚ n) → ℝ, Vojta.Weil H h ∧
      ∀ x : Fin (n + 1) → ℤ, IsPrimitiveRelation Finset.univ x →
        ∀ p : Vojta.AlgPt (projection ℚ n),
          (∀ i j : Fin n, p.val (IsLocalRing.closedPoint _) ∈
            ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) ℚ)
              {C (x i.succ : ℚ) * X j - C (x j.succ : ℚ) * X i}) →
            h p = Real.log (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) := by
  let P := Proj (homogeneousSubmodule (Fin n) ℚ)
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let : IsIntegral P := polynomial_proj_isIntegral ℚ (Fin n)
  let : IsProper (projection ℚ n) := projection_isProper ℚ n
  let h (p : Vojta.AlgPt (projection ℚ n)) :=
    coordinateRawHeight (⟨p.val⟩ : pt P (AlgebraicClosure ℚ))
  have r := reference_represents (n := n) ℚ hn hH
  obtain ⟨g, hg⟩ := Vojta.Geometry.exists_isWeil (projection ℚ n) (referenceO1 ℚ n)
  obtain ⟨B, hB⟩ := hg.projective Vojta.Geometry.centerSpec (projection ℚ n)
    (fullRawTuple_generates ℚ)
  refine ⟨h, (r.weil_iff (π := projection ℚ n)).2 ⟨g, hg, B, ?_⟩,
    fun x hx p hp ↦ coordinateRawHeight_eq ⟨p.val⟩ x hx hp⟩
  intro p
  let D := Vojta.Geometry.Point.fieldOfDefinition p
  change |coordinateRawHeight (⟨p.val⟩ : pt P (AlgebraicClosure ℚ)) - _| ≤ B
  rw [coordinateRawHeight_desc p D, ← Vojta.Comparison.supp_desc p D, abs_sub_comm]
  exact hB (⟨D.desc.val⟩ : pt P D.F)

end AbcDConjecture.Threshold
