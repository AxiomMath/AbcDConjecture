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
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Geometry.Plane.Descent.Pullback
import AbcDConjecture.Geometry.Plane.PolynomialHeight
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Set.Insert
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Tactic.FinCases

/-! # A polynomial parametrization of a cancellation line -/

namespace AbcDConjecture

open Polynomial Vojta.Unbounded.Four
open scoped BigOperators IntermediateField

/-- The coordinates `(X, -X, 1, -1)` have no common root and are not proportional. -/
public theorem cancellationLine_polynomialRelation {K : Type*} [Field K] :
    IsNonconstantPolynomialRelation (![X, -X, 1, -1] : Fin 4 → Polynomial K) := by
  let x : Fin 4 → Polynomial K := ![X, -X, 1, -1]
  have hn (i : Fin 4) : x i ≠ 0 := by fin_cases i <;> simp [x]
  change IsNonconstantPolynomialRelation x
  refine ⟨hn, by simp [Fin.sum_univ_four, x], fun _ ↦ ⟨2, by simp [x]⟩, ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨a, ha⟩ := hp 0
  obtain ⟨b, hb⟩ := hp 2
  have hcoeff {i : Fin 4} {c : K} (h : x i = C c * p) : c ≠ 0 := by
    rintro rfl
    exact hn i (by simpa using h)
  have hd₀ := congrArg natDegree ha
  have hd₂ := congrArg natDegree hb
  rw [natDegree_C_mul (hcoeff ha)] at hd₀
  rw [natDegree_C_mul (hcoeff hb)] at hd₂
  simpa [x] using hd₀.trans hd₂.symm

/-- The tuple `(X, -X, 1, -1)` marks zero and infinity on the parameter line. In the chart
with unit coordinate `2`, the first ratio is the parameter itself, so the normalized image
also has two marked points. -/
public theorem cancellationLine_markCounts {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] :
    let x : Fin 4 → Polynomial K := ![X, -X, 1, -1]
    geometricRootCount x = 2 ∧ PolynomialImage.markCount x 2 = 2 := by
  intro x
  have hrel : IsNonconstantPolynomialRelation x := cancellationLine_polynomialRelation
  have hD : maxCoordinateDegree x = 1 := by
    unfold maxCoordinateDegree
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [x]
    · simpa [x] using
        (Finset.le_sup (f := fun i ↦ (x i).natDegree) (Finset.mem_univ (0 : Fin 4)))
  have hN : geometricRootCount x = 2 := by
    classical
    have hprod : (∏ i, x i) = (X : Polynomial K) ^ 2 := by
      simp [Fin.prod_univ_four, x, pow_two]
    have hinfty : ∃ i, (x i).natDegree < maxCoordinateDegree x := ⟨2, by simp [x, hD]⟩
    rw [geometricRootCount, hprod, roots_X_pow, two_nsmul]
    simp [hinfty]
  let E := PolynomialImage.field x 2
  let t : E := PolynomialImage.coords x 2 0
  have htX : E.val t = RatFunc.X := by
    change algebraMap (Polynomial K) (RatFunc K) (x 0) /
      algebraMap (Polynomial K) (RatFunc K) (x 2) = _
    simp [x, RatFunc.algebraMap_X]
  have hE : E = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X]
    exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (htX ▸ t.property))
  have ht : Nonconstant K t := by
    rw [← nonconstant_map_iff E.val, htX]
    exact Plane.Descent.parameter_X_nonconstant
  have htgen : K⟮t⟯ = ⊤ := by
    apply IntermediateField.lift_injective E
    rw [IntermediateField.lift_adjoin_simple, show t.val = RatFunc.X from htX,
      RatFunc.adjoin_X, IntermediateField.lift_top, hE]
  have hy : (fun i ↦ aeval t (x i)) = PolynomialImage.coords x 2 := by
    funext i
    apply E.val.injective
    change E.val (aeval t (x i)) = E.val (PolynomialImage.coords x 2 i)
    rw [← aeval_algHom_apply E.val, htX, RatFunc.aeval_X_left_eq_algebraMap]
    change _ = algebraMap (Polynomial K) (RatFunc K) (x i) /
      algebraMap (Polynomial K) (RatFunc K) (x 2)
    simp [show x 2 = 1 by rfl]
  have h := (Plane.polynomial_height t ht htgen x hrel.1 hrel.2.2.1).2
  rw [hy, hN] at h
  exact ⟨hN, h⟩

end AbcDConjecture
