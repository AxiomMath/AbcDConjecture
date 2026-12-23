/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

import AbcDConjecture.Geometry.OpenCoverDimension
public import AbcDConjecture.Remarks.Fermat.PlaneMap.Diagonal.Charts
public import AbcDConjecture.Remarks.Fermat.PlaneMap.Diagonal.Model
public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.Topology.KrullDimension
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Order.RelSeries
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Sober

/-! # The diagonal curve has dimension one -/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial Order

namespace AbcDConjecture.Remarks.Fermat

private theorem dimension_one_of_monic {R : Type*} [CommRing R] {p : Polynomial R}
    (hp : p.Monic) (hdeg : 0 < p.degree) (hR : ringKrullDim R = 1) :
    ringKrullDim (AdjoinRoot p) = 1 := by
  have : Algebra.IsIntegral R (AdjoinRoot p) := AdjoinRoot.isIntegral_of_monic hp
  let f := PrimeSpectrum.comap (algebraMap R (AdjoinRoot p))
  apply le_antisymm
  · rw [← hR]
    apply krullDim_le_of_strictMono f
    intro x y hxy
    have := x.isPrime
    exact Ideal.IsIntegral.under_lt_under (R := R) (I := x.asIdeal) (J := y.asIdeal) hxy
  · obtain ⟨l, hl⟩ := le_krullDim_iff (n := 1).mp hR.ge
    have hinj : Function.Injective (algebraMap R (AdjoinRoot p)) :=
      AdjoinRoot.of.injective_of_monic_of_degree_pos hp hdeg
    have := l.head.isPrime
    have hbot : (⊥ : Ideal (AdjoinRoot p)).under R ≤ l.head.asIdeal := by
      intro x hx
      change algebraMap R (AdjoinRoot p) x ∈ (⊥ : Ideal (AdjoinRoot p)) at hx
      rw [Ideal.mem_bot] at hx
      have hx0 : x = 0 := hinj (by simpa using hx)
      rw [hx0]
      exact l.head.asIdeal.zero_mem
    obtain ⟨P, _, hP, hPl⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal ⊥ hbot
    have : P.LiesOver l.head.asIdeal := ⟨hPl.symm⟩
    obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    exact le_krullDim_iff.mpr ⟨L, hL.trans hl⟩

/-- The affine chart equation is monic in one of its two variables after scaling by a unit,
so its ring is integral over a polynomial ring in one variable and has the same dimension. -/
theorem diagonalChartRing_dimension {K : Type*} [Field K] (n : ℕ) (hn : 0 < n)
    (a : Fin 3 → Kˣ) (i : Fin 3) : ringKrullDim (DiagonalChartRing n a i) = 1 := by
  classical
  let e := finSuccAboveEquiv i
  let E := (renameEquiv K e.symm).trans (finSuccEquiv K 1)
  let b (j : Fin 2) : Kˣ := a (e j).val
  let R := MvPolynomial (Fin 1) K
  let z : R := C (a i : K) + ∑ j : Fin 1, C (b j.succ : K) * X j ^ n
  let u : Rˣ := Units.map (C : K →+* R).toMonoidHom (b 0)
  let p : Polynomial R := Polynomial.X ^ n + Polynomial.C (↑u⁻¹ * z)
  let g : MvPolynomial {j : Fin 3 // j ≠ i} K :=
    C (a i : K) + ∑ j : {j : Fin 3 // j ≠ i}, C (a j : K) * X j ^ n
  have hC (c : K) : finSuccEquiv K 1 (C c) = Polynomial.C (C c) := by
    rw [finSuccEquiv_apply, eval₂Hom_C]
    rfl
  have hE : E g = Polynomial.C (u : R) * Polynomial.X ^ n + Polynomial.C z := by
    have hs : (∑ j : {j : Fin 3 // j ≠ i}, C (a j : K) * X j ^ n) =
        ∑ j : Fin 2, C (b j : K) * X (e j) ^ n := (e.sum_comp _).symm
    rw [show g = C (a i : K) + ∑ j : Fin 2, C (b j : K) * X (e j) ^ n from
      congrArg (C (a i : K) + ·) hs]
    simp only [E, AlgEquiv.trans_apply, map_add, map_sum, map_mul, map_pow,
      renameEquiv_apply, rename_C, rename_X, Equiv.symm_apply_apply, hC]
    rw [Fin.sum_univ_succ, finSuccEquiv_X_zero]
    simp only [finSuccEquiv_X_succ]
    simp only [z, u, Units.coe_map, RingHom.toMonoidHom_eq_coe, map_add, map_sum,
      map_mul, map_pow]
    ac_rfl
  have hEp : E g = Polynomial.C (u : R) * p := by
    rw [hE]
    simp only [p, mul_add, ← map_mul]
    simp [← mul_assoc]
  let I : Ideal (MvPolynomial {j : Fin 3 // j ≠ i} K) := Ideal.span {g}
  let J : Ideal (Polynomial R) := Ideal.span {p}
  have hIJ : I.map E.toRingEquiv = J := by
    change I.map E.toRingHom = J
    rw [show I = Ideal.span {g} from rfl, Ideal.map_span, Set.image_singleton]
    change Ideal.span {E g} = Ideal.span {p}
    rw [hEp]
    apply le_antisymm
    · rw [Ideal.span_singleton_le_span_singleton]
      exact dvd_mul_left _ _
    · rw [Ideal.span_singleton_le_span_singleton]
      refine ⟨Polynomial.C (↑u⁻¹ : R), ?_⟩
      rw [mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]
  let eqv : DiagonalChartRing n a i ≃+* AdjoinRoot p :=
    Ideal.quotientEquiv I J E.toRingEquiv hIJ.symm
  rw [eqv.ringKrullDim]
  have hp : p.Monic := Polynomial.leadingCoeff_X_pow_add_C hn
  apply dimension_one_of_monic hp
  · rw [Polynomial.degree_eq_natDegree hp.ne_zero,
      Polynomial.natDegree_X_pow_add_C]
    exact_mod_cast hn
  · simp [R, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]

/-- The scheme dimension is one if each affine coordinate ring has dimension one. -/
private theorem diagonalCurve_dimension_of_charts {K : Type*} [Field K] {n : ℕ} {a : Fin 3 → Kˣ}
    (charts : ∀ i, DiagonalChartPresentation n a i)
    (h : ∀ i, ringKrullDim (DiagonalChartRing n a i) = 1) :
    topologicalKrullDim (diagonalCurve n a) = 1 := by
  let U := diagonalChartCover charts
  have hU (i : U.I₀) : topologicalKrullDim (U.X i) = 1 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans (h i)
  apply le_antisymm
  · exact topologicalKrullDim_le_of_openCover U 1 (fun i ↦ (hU i).le)
  · let i : U.I₀ := (0 : Fin 3)
    exact (hU i).ge.trans (U.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- The diagonal hypersurface in the projective plane has dimension one. -/
theorem diagonalCurve_dimension {K : Type*} [Field K] (k : ℕ) (hk : 0 < k)
    (a : Fin 3 → Kˣ) : topologicalKrullDim (diagonalCurve k a) = 1 :=
  diagonalCurve_dimension_of_charts (diagonalChart k a) (diagonalChartRing_dimension k hk a)

end AbcDConjecture.Remarks.Fermat
