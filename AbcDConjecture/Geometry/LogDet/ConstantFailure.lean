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
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.RatFunc.Defs
import AbcDConjecture.Geometry.Plane.Descent.Pullback
import AbcDConjecture.Geometry.Plane.Parameter
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Set.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic

/-! # §3, after Proposition 3.1: why projective nonconstancy matters -/

public section

open scoped BigOperators

namespace AbcDConjecture.LogDet

open Vojta.Unbounded.Four

/-- §3, after Proposition 3.1: `(1, 1, -2)` on the projective line has no vanishing
proper subsum. Its height is zero, but the log degree with empty boundary is negative,
so every positive length coefficient gives a false upper bound. -/
theorem constant_length_bound_failure (k : Type*)
    [Field k] [IsAlgClosed k] [CharZero k] :
    let x : Fin 3 → RatFunc k := ![1, 1, -2]
    (∀ i, x i ≠ 0) ∧ (∑ i, x i) = 0 ∧ NoVanishingSubsum Finset.univ x ∧
      marks k x = ∅ ∧ deg (lineDiv k x) = 0 ∧
      ∀ T : ℤ, 1 ≤ T →
        ¬ deg (lineDiv k x) ≤ T * (2 * (genus k (RatFunc k) : ℤ) - 2 + (marks k x).ncard) := by
  intro x
  have hx (i : Fin 3) : x i ≠ 0 := by
    fin_cases i <;> norm_num [x]
  have hsum : ∑ i, x i = 0 := by
    norm_num [Fin.sum_univ_three, x]
  have hsub : NoVanishingSubsum Finset.univ x := by
    intro I hI hproper
    rw [← Finset.sum_ite_mem_eq, Fin.sum_univ_three]
    by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h1 : (1 : Fin 3) ∈ I <;>
      by_cases h2 : (2 : Fin 3) ∈ I <;> norm_num [x, h0, h1, h2]
    · exact (Finset.ssubset_iff_subset_ne.mp hproper).2
        (Finset.ext fun i ↦ by fin_cases i <;> simp [h0, h1, h2])
    · obtain ⟨i, hi⟩ := hI
      fin_cases i <;> contradiction
  have hconst (i : Fin 3) : algebraMap k (RatFunc k) (![1, 1, -2] i) = x i := by
    fin_cases i
    · exact RingHom.map_one _
    · exact RingHom.map_one _
    · change algebraMap k (RatFunc k) (-2 : k) = -2
      simp only [RingHom.map_neg, map_ofNat]
  have hord (P : Place k (RatFunc k)) (i : Fin 3) : P.ord (x i) = 0 := by
    rw [← hconst i, P.ord_algebraMap]
  have hmarks : marks k x = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro P ⟨i, j, hij⟩
    exact hij ((hord P i).trans (hord P j).symm)
  have hdiv (i : Fin 3) : divs (k := k) (x i) = 0 := by
    have hcoeff := Classical.epsilon_spec (p := fun D : Divisor k (RatFunc k) ↦
      ∀ P, D P = P.ord (x i)) ⟨0, fun P ↦ (hord P i).symm⟩
    exact Finsupp.ext fun P ↦ (hcoeff P).trans (hord P i)
  have hdeg : deg (lineDiv k x) = 0 := by
    suffices hline : lineDiv k x = 0 by rw [hline, AddMonoidHom.map_zero]
    unfold lineDiv
    apply Finset.sup'_eq_of_forall
    intro i _
    rw [hdiv i, neg_zero]
  have hg : genus k (RatFunc k) = 0 :=
    (Plane.rational_parameter RatFunc.X Plane.Descent.parameter_X_nonconstant
      RatFunc.adjoin_X).1
  refine ⟨hx, hsum, hsub, hmarks, hdeg, fun T hT ↦ ?_⟩
  simpa [hdeg, hmarks, hg] using
    not_le_of_gt (mul_neg_of_pos_of_neg (lt_of_lt_of_le Int.zero_lt_one hT)
      (by decide : (-2 : ℤ) < 0))

end AbcDConjecture.LogDet
