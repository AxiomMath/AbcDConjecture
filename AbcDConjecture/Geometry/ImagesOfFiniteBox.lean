/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.FourTermImage
public import AbcDConjecture.Identities.RootCount
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
public import AbcDConjecture.Vojta.Unbounded.Four.MinimalExceptionStatement
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Nullstellensatz
import AbcDConjecture.Geometry.Plane.ImageDescent
import AbcDConjecture.Geometry.Plane.ImageField
import AbcDConjecture.Transcendence.Basic
import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Image
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.FractionRing

/-! # Image curves of four-term identities in a finite exceptional box -/

public section

namespace AbcDConjecture

open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Vojta.Unbounded (MinimalFourTermException)
open AbcDConjecture.Vojta.Unbounded.Four (Poly Curve bad)
open scoped BigOperators

private theorem relation_map {K L : Type*} [Field K] [Field L] (e : K ≃+* L)
    {x : Fin 4 → Polynomial K} (hx : IsNonconstantPolynomialRelation x) :
    IsNonconstantPolynomialRelation (fun i ↦ (x i).map e.toRingHom) := by
  obtain ⟨hne, hsum, hroot, hprop⟩ := hx
  have hinj := Polynomial.map_injective (f := e.toRingHom) e.injective
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    exact hne i (hinj (by simpa using hi))
  · simpa only [map_sum, Polynomial.coe_mapRingHom, map_zero] using
      congrArg (Polynomial.mapRingHom e.toRingHom) hsum
  · intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    obtain ⟨i, hi⟩ := hroot a
    refine ⟨i, ?_⟩
    change ((x i).map e.toRingHom).eval (e.toRingHom a) ≠ 0
    rw [Polynomial.eval_map_apply]
    simpa only [map_zero] using e.toRingHom.injective.ne hi
  · rintro ⟨p, hp⟩
    obtain ⟨q, rfl⟩ := (Polynomial.mapEquiv e).surjective p
    apply hprop
    refine ⟨q, fun i ↦ ?_⟩
    obtain ⟨b, hb⟩ := hp i
    obtain ⟨a, rfl⟩ := e.surjective b
    have ha : e.toRingHom a = e a := rfl
    exact ⟨a, hinj (by
      simpa only [Polynomial.map_mul, Polynomial.map_C, Polynomial.mapEquiv_apply,
        ← RingEquiv.toRingHom_eq_coe, ha] using hb)⟩

private theorem maxCoordinateDegree_map {K L : Type*} [Field K] [Field L] (e : K ≃+* L)
    (x : Fin 4 → Polynomial K) :
    maxCoordinateDegree (fun i ↦ (x i).map e.toRingHom) = maxCoordinateDegree x := by
  simp only [maxCoordinateDegree,
    Polynomial.natDegree_map_eq_of_injective (f := e.toRingHom) e.injective]

private theorem geometricRootCount_map {K L : Type*} [Field K] [Field L] [IsAlgClosed K]
    (e : K ≃+* L) (x : Fin 4 → Polynomial K) :
    geometricRootCount (fun i ↦ (x i).map e.toRingHom) = geometricRootCount x := by
  classical
  have hdeg := maxCoordinateDegree_map e x
  unfold geometricRootCount
  simp only [hdeg, Polynomial.natDegree_map_eq_of_injective (f := e.toRingHom) e.injective]
  rw [← Polynomial.map_prod,
    (IsAlgClosed.splits (∏ i, x i)).roots_map_of_injective (i := e.toRingHom) e.injective,
    Multiset.toFinset_map, Finset.card_image_of_injective _ e.toRingHom.injective]
  by_cases h : ∃ i, (x i).natDegree < maxCoordinateDegree x <;> simp [h]

private theorem imageIdeal_map {K L : Type*} [Field K] [Field L] (e : K ≃+* L)
    (x : Fin 4 → Polynomial K) :
    let fK := algebraMap (Polynomial K) (RatFunc K)
    let fL := algebraMap (Polynomial L) (RatFunc L)
    MvPolynomial.vanishingIdeal K {fun i : Fin 2 ↦ fK (x i.succ.castSucc) / fK (x 0)} =
      (MvPolynomial.vanishingIdeal L
        {fun i : Fin 2 ↦ fL ((x i.succ.castSucc).map e.toRingHom) /
          fL ((x 0).map e.toRingHom)}).comap (MvPolynomial.mapEquiv (Fin 2) e).toRingHom := by
  dsimp only
  let fK := algebraMap (Polynomial K) (RatFunc K)
  let fL := algebraMap (Polynomial L) (RatFunc L)
  let y (i : Fin 2) := fK (x i.succ.castSucc) / fK (x 0)
  let z (i : Fin 2) := fL ((x i.succ.castSucc).map e.toRingHom) / fL ((x 0).map e.toRingHom)
  let eF : RatFunc K ≃+* RatFunc L :=
    IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv e)
  have hpoly (p : Polynomial K) : eF (fK p) = fL (p.map e.toRingHom) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap (Polynomial.mapEquiv e) p
  have hratio : (fun i ↦ eF.toRingHom (y i)) = z := by
    funext i
    change eF (y i) = z i
    simp only [y, z, map_div₀, hpoly]
  have hcoeff : eF.toRingHom.comp (algebraMap K (RatFunc K)) =
      (algebraMap L (RatFunc L)).comp e.toRingHom := by
    ext a
    change eF (algebraMap K (RatFunc K) a) = algebraMap L (RatFunc L) (e a)
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K), hpoly,
      IsScalarTower.algebraMap_apply L (Polynomial L) (RatFunc L)]
    rw [Polynomial.algebraMap_eq, Polynomial.algebraMap_eq, Polynomial.map_C]
    rfl
  ext p
  change p ∈ MvPolynomial.vanishingIdeal K {y} ↔
    (MvPolynomial.mapEquiv (Fin 2) e) p ∈ MvPolynomial.vanishingIdeal L {z}
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.mem_vanishingIdeal_singleton_iff]
  have heval : eF (MvPolynomial.aeval y p) =
      MvPolynomial.aeval z (MvPolynomial.mapEquiv (Fin 2) e p) := by
    simp only [MvPolynomial.aeval_def, MvPolynomial.mapEquiv_apply, MvPolynomial.eval₂_map]
    change eF.toRingHom (p.eval₂ (algebraMap K (RatFunc K)) y) = _
    rw [MvPolynomial.hom_eval₂, hratio, hcoeff, RingEquiv.toRingHom_eq_coe]
  rw [← heval, eF.map_eq_zero_iff]

/-- Finiteness of the exceptional equations at `c > 1` gives finitely many image curves of
four-term polynomial identities with maximum degree `D ≥ c * (N - 2)`, where `N` is the marked
parameter count. -/
theorem finiteImages_of_finite_bad (c : ℝ) (hc : 1 < c) (hfinite : (bad c).Finite) :
    (polynomialImagesAbove c).Finite := by
  let e : qbar ≃ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosure.equiv ℚ qbar (AlgebraicClosure ℚ)
  let transport (p : Poly) : Ideal (MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) :=
    (Ideal.span {p}).comap (MvPolynomial.mapEquiv (Fin 2) e.symm.toRingEquiv).toRingHom
  apply (hfinite.image transport).subset
  unfold polynomialImagesAbove
  rintro I ⟨x, hx, hcx, hI⟩
  let x' (i : Fin 4) := (x i).map e.symm.toRingEquiv.toRingHom
  have hx' : IsNonconstantPolynomialRelation x' := relation_map e.symm.toRingEquiv hx
  obtain ⟨s, hs, -⟩ := Plane.image_field x' hx'
  obtain ⟨hg, d, hd, hD_eq, hN⟩ := Plane.image_descent x' hx' s hs
  have hdegree : maxCoordinateDegree x' = maxCoordinateDegree x :=
    maxCoordinateDegree_map e.symm.toRingEquiv x
  have hcount : geometricRootCount x' = geometricRootCount x :=
    geometricRootCount_map e.symm.toRingEquiv x
  have hD' : (maxCoordinateDegree x : ℝ) = (d : ℝ) * (s.m : ℝ) := by
    rw [← hdegree]
    exact_mod_cast hD_eq
  have hN' : (d : ℝ) * ((s.r : ℝ) - 2) ≤ (geometricRootCount x : ℝ) - 2 := by
    rw [← hcount]
    exact_mod_cast hN
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  -- Cancel the positive cover degree in `c * d * (r - 2) ≤ c * (N - 2) ≤ D = d * m`.
  have hm : c * ((s.r : ℝ) - 2) ≤ (s.m : ℝ) := by
    apply le_of_mul_le_mul_left _ hd'
    rw [mul_left_comm (d : ℝ) c, ← hD']
    exact (mul_le_mul_of_nonneg_left hN' (le_trans zero_le_one hc.le)).trans hcx
  refine ⟨s.poly, ⟨s, Or.inl ⟨hg, hm⟩, rfl⟩, ?_⟩
  have htransport := imageIdeal_map e.symm.toRingEquiv x
  unfold fourTermImageIdeal at hI
  dsimp only at hI htransport hs
  rw [hs, hI] at htransport
  simpa only [transport, Curve.ideal] using htransport.symm

/-- The four-term exception theorem gives finitely many image curves of polynomial identities
with `D ≥ c * (N - 2)`, where `D` is the maximum degree and `N` the marked parameter count. -/
theorem finiteImages_of_inputD (c : ℝ) (hc : 1 < c) (hD : MinimalFourTermException) :
    (polynomialImagesAbove c).Finite :=
  finiteImages_of_finite_bad c hc (hD.1 c hc).finite

end AbcDConjecture
