/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
import AbcDConjecture.Geometry.Plane.Descent.Pullback
import AbcDConjecture.Geometry.Plane.Parameter
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! # §3, Input F: three section zeros on the projective line -/

public section

open scoped BigOperators

namespace AbcDConjecture.LogDet

open Vojta.Unbounded.Four

/-- §3, Input F: the coordinate sections of `(t, 1, -t-1)` have singleton zero sets
at `0`, infinity, and `-1`, respectively. Their individual zero counts sum to three. -/
theorem three_section_zeros (k : Type*) [Field k]
    [IsAlgClosed k] [CharZero k] :
    let t : RatFunc k := RatFunc.X
    let x : Fin 3 → RatFunc k := ![t, 1, -t - 1]
    let Z := fun j : Fin 3 ↦ {P : Place k (RatFunc k) | ∃ i, P.ord (x i) < P.ord (x j)}
    ∃ P₀ O Pm : Place k (RatFunc k),
      P₀.value t = some 0 ∧ O.value t = none ∧ Pm.value t = some (-1) ∧
      Z 0 = {P₀} ∧ Z 1 = {O} ∧ Z 2 = {Pm} ∧ (∑ j, (Z j).ncard) = 3 := by
  classical
  intro t x Z
  obtain ⟨_, hvalue, hpoly⟩ :=
    Plane.rational_parameter t Plane.Descent.parameter_X_nonconstant RatFunc.adjoin_X
  have hlinear (P : Place k (RatFunc k)) (b : k) :
      P.ord (t - algebraMap k (RatFunc k) b) =
        (P.value t).elim (-1) (fun a ↦ if a = b then 1 else 0) := by
    have h := hpoly P _ (Polynomial.X_sub_C_ne_zero b)
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h
    rw [h]
    cases P.value t with
    | none => simp only [Option.elim_none, Polynomial.natDegree_X_sub_C, Nat.cast_one]
    | some a => simp [Polynomial.rootMultiplicity_X_sub_C, apply_ite]
  have hfirst (P : Place k (RatFunc k)) :
      P.ord t = (P.value t).elim (-1) (fun a ↦ if a = 0 then 1 else 0) := by
    simpa only [map_zero, sub_zero] using hlinear P 0
  have hthird (P : Place k (RatFunc k)) :
      P.ord (-t - 1) = (P.value t).elim (-1) (fun a ↦ if a = -1 then 1 else 0) := by
    rw [show -t - 1 = -(t - algebraMap k (RatFunc k) (-1)) by simp [sub_eq_add_neg, add_comm],
      P.ord_neg, hlinear]
  have htest (P : Place k (RatFunc k)) :
      (P ∈ Z 0 ↔ P.value t = some 0) ∧ (P ∈ Z 1 ↔ P.value t = none) ∧
        (P ∈ Z 2 ↔ P.value t = some (-1)) := by
    cases hv : P.value t with
    | none => simp [Z, x, Fin.exists_iff_succ, hfirst, hthird, hv]
    | some a =>
      by_cases h₀ : a = 0 <;> by_cases hm : a = -1 <;>
        simp [Z, x, Fin.exists_iff_succ, hfirst, hthird, hv, h₀, hm]
  obtain ⟨P₀, h₀⟩ := hvalue.surjective (some 0)
  obtain ⟨O, hO⟩ := hvalue.surjective none
  obtain ⟨Pm, hm⟩ := hvalue.surjective (some (-1))
  have hsingleton (j : Fin 3) (P : Place k (RatFunc k)) {v : Option k}
      (hP : P.value t = v) (h : ∀ Q, Q ∈ Z j ↔ Q.value t = v) : Z j = {P} := by
    rw [← hP] at h
    exact Set.ext fun Q ↦ (h Q).trans (hvalue.injective.eq_iff.trans Set.mem_singleton_iff.symm)
  have hZ₀ := hsingleton 0 P₀ h₀ fun Q ↦ (htest Q).1
  have hZ₁ := hsingleton 1 O hO fun Q ↦ (htest Q).2.1
  have hZm := hsingleton 2 Pm hm fun Q ↦ (htest Q).2.2
  exact ⟨P₀, O, Pm, h₀, hO, hm, hZ₀, hZ₁, hZm,
    by simp [Fin.sum_univ_three, hZ₀, hZ₁, hZm]⟩

end AbcDConjecture.LogDet
