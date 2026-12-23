/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Identities.RootCount
public import AbcDConjecture.Remarks.Reparametrization
public import AbcDConjecture.Remarks.Reparametrization.Image
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Nullstellensatz
import AbcDConjecture.Remarks.Reparametrization.Line
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # Reparametrization of a polynomial relation -/

namespace AbcDConjecture

/-- If every chart ratio were constant, the coordinates would be scalar multiples of `x j`. -/
private theorem field_ne_bot_of_not_proportional {K ι : Type*} [Field K]
    (x : ι → Polynomial K) (j : ι) (hj : x j ≠ 0)
    (hprop : ¬ ∃ p : Polynomial K, ∀ i, ∃ c : K, x i = Polynomial.C c * p) :
    PolynomialImage.field x j ≠ ⊥ := by
  intro h
  apply hprop
  refine ⟨x j, fun i ↦ ?_⟩
  have hm : PolynomialImage.ratio x j i ∈ PolynomialImage.field x j :=
    (PolynomialImage.coords x j i).property
  rw [h, IntermediateField.mem_bot] at hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, RatFunc.algebraMap_injective K ?_⟩
  change algebraMap K (RatFunc K) c = _ / _ at hc
  simpa only [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] using
    (eq_div_iff (RatFunc.algebraMap_ne_zero hj)).mp hc |>.symm

/-- Remark 4.1. Rational reparametrization preserves the image curve of a primitive
polynomial tuple. Height multiplies by the cover degree, while the logarithmic marked degree
grows by at least that factor. Every positive slope inequality descends to the normalized
image. On the cancellation line `(X, -X, 1, -1)` the parameter line and the normalized image
each have two marked points, so both differences `N - 2` and `r - 2` vanish. -/
public theorem polynomialParametrization_reparametrization {K ι : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] [Fintype ι] (x : ι → Polynomial K) (j : ι)
    (hx : ∀ i, x i ≠ 0) (hbase : ∀ a : K, ∃ i, (x i).eval a ≠ 0)
    (hprop : ¬ ∃ p : Polynomial K, ∀ i, ∃ c : K, x i = Polynomial.C c * p) :
    (letI : Nonempty ι := ⟨j⟩
     let e := Module.finrank (PolynomialImage.field x j) (RatFunc K)
     let m := PolynomialImage.degree x j
     let r := PolynomialImage.markCount x j
     let D := maxCoordinateDegree x
     let N := geometricRootCount x
     (∀ φ : RatFunc K, (¬ ∃ c, φ = RatFunc.C c) →
       MvPolynomial.vanishingIdeal K
         {fun i ↦ Polynomial.aeval φ (x i) / Polynomial.aeval φ (x j)} =
         MvPolynomial.vanishingIdeal K {PolynomialImage.ratio x j}) ∧
       0 < e ∧ D = e * m ∧ (e : ℤ) * ((r : ℤ) - 2) ≤ (N : ℤ) - 2 ∧
       ∀ c : ℝ, 0 < c → c * ((N : ℝ) - 2) ≤ D → c * ((r : ℝ) - 2) ≤ m) ∧
    (let y : Fin 4 → Polynomial K := ![Polynomial.X, -Polynomial.X, 1, -1]
     (geometricRootCount y : ℤ) - 2 = 0 ∧ (PolynomialImage.markCount y 2 : ℤ) - 2 = 0) := by
  constructor
  · exact ⟨fun φ hφ ↦ vanishingIdeal_ratios_aeval_eq x (x j) φ hφ,
      reparametrization_ratio x j hx hbase (field_ne_bot_of_not_proportional x j (hx j) hprop)⟩
  · intro y
    have h : geometricRootCount y = 2 ∧ PolynomialImage.markCount y 2 = 2 :=
      cancellationLine_markCounts
    simp [h.1, h.2]

end AbcDConjecture
