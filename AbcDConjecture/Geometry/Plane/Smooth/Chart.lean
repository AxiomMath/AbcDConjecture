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
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Extension.Generators
import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-! # The Jacobian on the affine charts of the signed surface -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace AbcDConjecture.Plane

variable {K : Type} [Field K] (n : ℕ) (a : Fin 4 → Kˣ) (i : Fin 4)

private abbrev Ind := {j : Fin 4 // j ≠ i}

private abbrev eqn : MvPolynomial (Ind i) K :=
  C (a i : K) + ∑ j : Ind i, C (a j : K) * X j ^ n

private abbrev q : MvPolynomial (Ind i) K →ₐ[K] SurfaceChartRing n a i :=
  Ideal.Quotient.mkₐ K (Ideal.span {eqn n a i})

private abbrev t (j : Ind i) : SurfaceChartRing n a i := q n a i (X j)

private theorem span_t (hn : 0 < n) : Ideal.span (Set.range (t n a i)) = ⊤ := by
  let I := Ideal.span (Set.range (t n a i))
  have hs : (∑ j : Ind i, algebraMap K (SurfaceChartRing n a i) (a j : K) * t n a i j ^ n) ∈ I := by
    apply I.sum_mem
    intro j _
    apply I.mul_mem_left
    have hj : t n a i j ∈ I := Ideal.subset_span ⟨j, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ]
    exact I.mul_mem_left _ hj
  have hq : q n a i (eqn n a i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hc : algebraMap K (SurfaceChartRing n a i) (a i : K) ∈ I := by
    have he : algebraMap K (SurfaceChartRing n a i) (a i : K) =
        -(∑ j : Ind i, algebraMap K (SurfaceChartRing n a i) (a j : K) * t n a i j ^ n) := by
      apply eq_neg_of_add_eq_zero_left
      change q n a i (C (a i : K) + ∑ j : Ind i, C (a j : K) * X j ^ n) = 0 at hq
      have hC (b : K) : q n a i (C b) = algebraMap K (SurfaceChartRing n a i) b :=
        (q n a i).commutes b
      simpa only [map_add, map_sum, map_mul, map_pow, hC, t] using hq
    rw [he]
    exact I.neg_mem hs
  exact I.eq_top_of_isUnit_mem hc ((a i).isUnit.map (algebraMap K (SurfaceChartRing n a i)))

/-- The chart presentation with the variable `j` selected for the single relation. -/
def chartPre (j : {j : Fin 4 // j ≠ i}) :
    Algebra.PreSubmersivePresentation K (SurfaceChartRing n a i) {j : Fin 4 // j ≠ i} Unit where
  toPresentation :=
    { toGenerators := Algebra.Generators.ofAlgHom (q n a i) (by
        change Function.Surjective (Ideal.Quotient.mk (Ideal.span {eqn n a i}))
        exact Ideal.Quotient.mk_surjective)
      relation := fun _ ↦ eqn n a i
      span_range_relation_eq_ker := by
        rw [Algebra.Generators.ker_ofAlgHom]
        change Ideal.span (Set.range (fun _ : Unit ↦ eqn n a i)) =
          RingHom.ker (Ideal.Quotient.mk (Ideal.span {eqn n a i}))
        simp [Ideal.mk_ker] }
  map := fun _ ↦ j
  map_inj := Function.injective_of_subsingleton _

/-- The selected variable of the chart presentation. -/
@[simp] theorem chartPre_map (j : {j : Fin 4 // j ≠ i}) (u : Unit) :
    (chartPre n a i j).map u = j := by
  unfold chartPre
  rfl

/-- The generators of the chart presentation are the affine coordinate classes. -/
@[simp] theorem chartPre_val (j k : {j : Fin 4 // j ≠ i}) :
    (chartPre n a i j).val k = Ideal.Quotient.mk _ (X k) := by
  unfold chartPre
  rfl

/-- The Jacobian determinant for the pivot `j` is its affine partial derivative. -/
theorem chartPre_jacobian (j : {j : Fin 4 // j ≠ i}) :
    (chartPre n a i j).jacobian =
      algebraMap K (SurfaceChartRing n a i) ((a j : K) * n) *
        (Ideal.Quotient.mk _ (X j)) ^ (n - 1) := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique,
    Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  rw [(chartPre n a i j).toPresentation.toGenerators.algebraMap_apply]
  change aeval (t n a i) (pderiv j (eqn n a i)) = _
  rw [← show q n a i = aeval (t n a i) from mkₐ_eq_aeval _]
  have h (k : Ind i) : pderiv j (C (a k : K) * X k ^ n) =
      if j = k then C (a j : K) * (n : MvPolynomial (Ind i) K) * X j ^ (n - 1) else 0 := by
    by_cases h : j = k
    · subst k
      simp [Derivation.leibniz, mul_assoc]
    · simp [Derivation.leibniz, h, Ne.symm h]
  rw [map_add, map_sum]
  simp [h, eqn, map_mul, map_pow]

private theorem chartAway_smooth [CharZero K] (hn : 0 < n) (j : Ind i) :
    Algebra.Smooth K (Localization.Away (t n a i j)) := by
  let A := SurfaceChartRing n a i
  let x : A := t n a i j
  let B := Localization.Away x
  let P := chartPre n a i j
  let Q := Algebra.PreSubmersivePresentation.localizationAway B x
  have hx : IsUnit (algebraMap A B x) := IsLocalization.Away.algebraMap_isUnit x
  have hj : IsUnit (Q.comp P).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian]
    rw [Algebra.smul_def]
    rw [show Q.jacobian = algebraMap A B x from
      Algebra.PreSubmersivePresentation.localizationAway_jacobian (S := B) x]
    have hcoeff : IsUnit (algebraMap K A ((a j : K) * n)) :=
      (isUnit_iff_ne_zero.mpr (mul_ne_zero (a j).ne_zero (Nat.cast_ne_zero.mpr hn.ne'))).map _
    dsimp only [P]
    rw [chartPre_jacobian, map_mul, map_pow]
    exact ((hcoeff.map (algebraMap A B)).mul (hx.pow _)).mul hx
  let hS : Algebra.IsStandardSmooth K B :=
    (Algebra.SubmersivePresentation.mk (Q.comp P) hj).isStandardSmooth
  exact inferInstance

/-- Each affine chart is smooth: inverting any chart coordinate makes the corresponding
partial derivative a unit, and these principal opens cover the chart. -/
theorem surface_chart_smooth [CharZero K] (hn : 0 < n) :
    Smooth (Spec.algebraMap K (SurfaceChartRing n a i)) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  change (algebraMap K (SurfaceChartRing n a i)).Smooth
  apply RingHom.Smooth.ofLocalizationSpanTarget _ (Set.range (t n a i)) (span_t n a i hn)
  rintro ⟨_, ⟨j, rfl⟩⟩
  rw [← IsScalarTower.algebraMap_eq]
  exact RingHom.smooth_algebraMap.mpr (chartAway_smooth n a i hn j)

end AbcDConjecture.Plane
