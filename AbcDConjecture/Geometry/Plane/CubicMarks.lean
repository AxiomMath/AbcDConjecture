/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.CubicField
public import AbcDConjecture.Geometry.Plane.Parameter
public import AbcDConjecture.Geometry.Plane.PolynomialHeight
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
import AbcDConjecture.Identities.RootCount
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Boundary places of the parametrized cubic -/

public section

open AbcDConjecture.Vojta.Unbounded.Four
open AbcDConjecture.Transcendence (qbar)
open scoped BigOperators IntermediateField

namespace AbcDConjecture.Plane

noncomputable section

open Polynomial in
private def cubicTuple : Fin 4 → Polynomial qbar :=
  ![1, -X ^ 3, (X - 1) ^ 3, 3 * X * (X - 1)]

private theorem cubicTuple_ne (i : Fin 4) : cubicTuple i ≠ 0 := by
  have hp : (Polynomial.X - 1 : Polynomial qbar) ≠ 0 :=
    sub_ne_zero.mpr (by simpa using Polynomial.X_ne_C (1 : qbar))
  fin_cases i <;> simp [cubicTuple, hp]

private theorem cubicTuple_count : geometricRootCount cubicTuple = 3 := by
  classical
  let : DecidableEq qbar := Classical.decEq _
  have hprod : ∏ i, cubicTuple i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ cubicTuple_ne i
  have hr : (∏ i, cubicTuple i).roots.toFinset = {0, 1} := by
    ext a
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hprod, Polynomial.IsRoot,
      Finset.mem_insert, Finset.mem_singleton]
    simp [Fin.prod_univ_four, cubicTuple, sub_eq_zero]
  have hmax : (cubicTuple 1).natDegree ≤ maxCoordinateDegree cubicTuple := by
    rw [maxCoordinateDegree]
    exact Finset.le_sup (f := fun i ↦ (cubicTuple i).natDegree) (Finset.mem_univ _)
  have hex : ∃ i, (cubicTuple i).natDegree < maxCoordinateDegree cubicTuple := by
    refine ⟨0, lt_of_lt_of_le ?_ hmax⟩
    simp [cubicTuple, Polynomial.natDegree_pow]
  simp only [geometricRootCount, ite_eq_left hex]
  have hcard : (∏ i, cubicTuple i).roots.toFinset.card = 2 := by rw [hr]; simp
  exact congrArg (· + 1) hcard

/-- The cubic's rational parameter identifies its two finite marks and its mark at infinity. -/
theorem cubic_invariants :
    ∃ s : Curve, s.poly = (1 + MvPolynomial.X 0 + MvPolynomial.X 1) ^ 3 -
      27 * MvPolynomial.X 0 * MvPolynomial.X 1 ∧ s.g = 0 ∧ s.m = 3 ∧ s.r = 3 := by
  obtain ⟨s, hs, hm, e, hx, hy⟩ := cubic_function_field
  let t := e.symm (RatFunc.X : RatFunc qbar)
  have ht : Nonconstant qbar t := by
    rintro ⟨a, ha⟩
    have h := congrArg e ha
    have he : algebraMap qbar (RatFunc qbar) a = RatFunc.X := by simpa [t] using h
    exact RatFunc.transcendental_X (he ▸ isAlgebraic_algebraMap a)
  have hgen : qbar⟮t⟯ = ⊤ := by
    have h := congrArg (fun A : IntermediateField qbar (RatFunc qbar) ↦ A.map e.symm.toAlgHom)
      (RatFunc.adjoin_X (K := qbar))
    simpa [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, t] using h
  have hv : (fun i ↦ Polynomial.aeval t (cubicTuple i)) = s.f := by
    funext i
    apply e.injective
    have hthree : Polynomial.aeval t (3 : Polynomial qbar) = 3 := map_ofNat _ _
    have hethree : e 3 = 3 := map_ofNat _ _
    fin_cases i <;> simp [cubicTuple, Curve.f, coords, hx, hy, hthree, hethree, t] <;> ring
  have hn : ∀ a : qbar, ∃ i, (cubicTuple i).eval a ≠ 0 :=
    fun a ↦ ⟨0, by simp [cubicTuple]⟩
  have h := (polynomial_height t ht hgen cubicTuple cubicTuple_ne hn).2
  rw [hv, cubicTuple_count] at h
  exact ⟨s, hs, (rational_parameter t ht hgen).1, hm, h⟩

end

end AbcDConjecture.Plane
