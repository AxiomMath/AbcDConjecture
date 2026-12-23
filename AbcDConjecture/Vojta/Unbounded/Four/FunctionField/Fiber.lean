/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Fibers of a map to the line

The fiber divisor at a value records the multiplicities of the places over it. Its degree is
independent of the value, including the point at infinity. For a nonconstant function, the
number of places in a fiber reaches the function degree exactly when each place in the fiber
has multiplicity one.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four

open Polynomial

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-- The fiber divisor of `x`, given by its pole divisor at infinity, and by the zero divisor
of `x - a` over a finite value `a`. -/
def fiberDiv (x : F) : Option k → Divisor k F
  | none => poles x
  | some a => poles (x - algebraMap k F a)⁻¹

/-- A fiber divisor is effective. -/
theorem fiberDiv_nonneg (x : F) (a : Option k) : 0 ≤ fiberDiv x a := by
  cases a <;> exact poles_nonneg _

/-- The fiber over a finite value is the pole divisor plus the principal divisor of `x - a`. -/
theorem fiberDiv_some [FinitenessOfSupport.{u, v} k] [IsCurve k F] (x : F) (a : k) :
    fiberDiv x (some a) = poles x + divs (x - algebraMap k F a) := by
  rw [fiberDiv, poles_inv, poles_sub_C]

/-- Every fiber divisor has degree equal to the degree of the function. -/
theorem deg_fiberDiv [DivisorTheory.{u, v} k] [IsCurve k F] (x : F) (a : Option k) :
    deg (fiberDiv x a) = fdeg (k := k) x := by
  cases a with
  | none => exact deg_poles _
  | some => rw [fiberDiv_some, map_add, deg_divs, add_zero, deg_poles]

/-! ## Polynomial evaluation -/

namespace Place

variable (P : Place k F) {x y : F}

private theorem val_le_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    P.valSub.valuation x ≤ P.valSub.valuation y ↔ P.ord y ≤ P.ord x := by
  rw [← P.reg_div_iff hx hy, ← P.mem_valSub, ← P.valSub.valuation_le_one_iff, map_div₀,
    div_le_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero _).mpr hy))]

private theorem val_eq_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    P.valSub.valuation x = P.valSub.valuation y ↔ P.ord x = P.ord y := by
  rw [le_antisymm_iff, val_le_iff P hx hy, val_le_iff P hy hx, and_comm, ← le_antisymm_iff]

private theorem ord_eq_of_val_eq
    (h : P.valSub.valuation x = P.valSub.valuation y) : P.ord x = P.ord y := by
  have hz : x = 0 ↔ y = 0 := by
    rw [← map_eq_zero P.valSub.valuation, h, map_eq_zero]
  by_cases hx : x = 0
  · rw [hx, hz.mp hx]
  exact (val_eq_iff P hx (mt hz.mpr hx)).mp h

/-- At a pole of `x`, evaluation of a polynomial multiplies the order by its degree. -/
theorem ord_aeval_of_neg (h : P.ord x < 0) (p : k[X]) :
    P.ord (aeval x p) = p.natDegree * P.ord x := by
  by_cases hp : p = 0
  · simp [hp]
  have : P.valSub.valuation.IsTrivialOn k := by
    refine ⟨fun a ha ↦ ?_⟩
    rw [← P.valSub.valuation.map_one,
      val_eq_iff P ((_root_.map_ne_zero _).mpr ha) one_ne_zero]
    simp
  have hv : 1 < P.valSub.valuation x := by
    rwa [← not_le, P.valSub.valuation_le_one_iff, P.mem_valSub, Reg, not_le]
  rw [← P.ord_pow]
  exact ord_eq_of_val_eq P (by
    rw [map_pow]
    exact valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hv hp)

/-- A positive-degree polynomial acts on finite values by evaluation and fixes infinity. -/
theorem value_aeval [PlaceTheory.{u, v} k] [IsCurve k F] (x : F) {p : k[X]}
    (hp : 0 < p.natDegree) : P.value (aeval x p) = (P.value x).map (fun a ↦ p.eval a) := by
  rcases lt_or_ge (P.ord x) 0 with h | h
  · have hn : P.ord (aeval x p) < 0 := by
      rw [P.ord_aeval_of_neg h]
      exact mul_neg_of_pos_of_neg (by exact_mod_cast hp) h
    rw [P.value_eq_none_iff.mpr hn, P.value_eq_none_iff.mpr h]
    rfl
  rw [P.value_eq_some h, P.value_eq_some (P.reg_aeval h p), P.res_aeval h]
  rfl

end Place

section PolynomialDegree

variable [FinitenessOfSupport.{u, v} k] [IsCurve k F]

/-- Polynomial evaluation scales the pole divisor by the polynomial's degree. -/
theorem poles_aeval (x : F) (p : k[X]) :
    poles (k := k) (aeval x p) = p.natDegree • poles x := by
  ext P
  rw [Finsupp.smul_apply]
  rcases lt_or_ge (P.ord x) 0 with h | h
  · rw [poles_apply, P.ord_aeval_of_neg h, poles_apply_of_neg h, nsmul_eq_mul, ← mul_neg]
    exact max_eq_left (mul_nonneg (Int.natCast_nonneg _) (neg_nonneg.mpr h.le))
  rw [poles_apply_eq_zero.mpr h, smul_zero, poles_apply_eq_zero]
  exact P.reg_aeval h p

/-- Polynomial evaluation multiplies the function degree by the polynomial's degree. -/
theorem fdeg_aeval (x : F) (p : k[X]) :
    fdeg (k := k) (aeval x p) = p.natDegree * fdeg (k := k) x := by
  refine Int.ofNat_inj.mp ?_
  rw [← deg_poles, poles_aeval, map_nsmul, deg_poles, nsmul_eq_mul, Nat.cast_mul]

end PolynomialDegree

/-! ## Fibers of nonconstant functions -/

namespace Nonconstant

variable {x : F} {P : Place k F}

/-- Evaluating a positive-degree polynomial on a nonconstant function is nonconstant. -/
theorem aeval [DivisorTheory.{u, v} k] [IsCurve k F] [IsAlgClosed k]
    (hx : Nonconstant k x) {p : k[X]} (hp : 0 < p.natDegree) :
    Nonconstant k (Polynomial.aeval x p) := by
  rw [← fdeg_pos_iff, fdeg_aeval]
  exact mul_pos hp hx.fdeg_pos

section Support

variable [FinitenessOfSupport.{u, v} k] [IsCurve k F]

/-- A place has positive fiber multiplicity exactly when its value is the given one. -/
theorem fiberDiv_pos (hx : Nonconstant k x) {a : Option k} :
    0 < fiberDiv x a P ↔ P.value x = a := by
  cases a with
  | none => rw [fiberDiv, poles_apply_pos, P.value_eq_none_iff]
  | some a =>
    rw [fiberDiv, poles_apply_pos, P.ord_inv, neg_neg_iff_pos,
      P.value_eq_iff_van, P.van_iff (hx.sub_algebraMap a).ne_zero]

/-- The support of the fiber divisor equals the set of places in the fiber. -/
theorem fiberDiv_support (hx : Nonconstant k x) (a : Option k) :
    ((fiberDiv x a).support : Set (Place k F)) = fiber x a := by
  ext P
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  exact (fiberDiv_nonneg x a P).lt_iff_ne'.symm.trans hx.fiberDiv_pos

/-- The fiber of a nonconstant function over any value is finite. -/
theorem finite_fiber (hx : Nonconstant k x) (a : Option k) : (fiber x a).Finite := by
  rw [← hx.fiberDiv_support]
  exact Finset.finite_toSet _

end Support

variable [DivisorTheory.{u, v} k] [IsCurve k F]

/-- The number of places in a fiber is at most the degree of the function. -/
theorem ncard_fiber_le (hx : Nonconstant k x) (a : Option k) :
    (fiber x a).ncard ≤ fdeg (k := k) x := by
  rw [← hx.fiberDiv_support, Set.ncard_coe_finset]
  have := support_card_le_deg (fiberDiv_nonneg x a)
  rw [deg_fiberDiv] at this
  exact_mod_cast this

/-- The fiber has the full number of places exactly when every multiplicity is at most one. -/
theorem ncard_fiber_eq_iff (hx : Nonconstant k x) (a : Option k) :
    (fiber x a).ncard = fdeg (k := k) x ↔ ∀ P, fiberDiv x a P ≤ 1 := by
  let D := fiberDiv x a
  have h (P) (hp : P ∈ D.support) : 1 ≤ D P :=
    Int.add_one_le_iff.mpr ((fiberDiv_nonneg x a P).lt_of_ne' (Finsupp.mem_support_iff.mp hp))
  have hone : (D.support.card : ℤ) = ∑ _P ∈ D.support, (1 : ℤ) := by simp
  rw [← hx.fiberDiv_support, Set.ncard_coe_finset, ← Int.ofNat_inj, hone,
    ← deg_fiberDiv x a, deg_apply, Finset.sum_eq_sum_iff_of_le h]
  refine ⟨fun eq P ↦ ?_, fun le P hp ↦ (h P hp).antisymm (le P)⟩
  by_cases hp : P ∈ D.support
  · exact (eq P hp).ge
  exact (Finsupp.notMem_support_iff.mp hp).le.trans zero_le_one

variable [IsAlgClosed k]

/-- A nonconstant function takes every finite value and the value at infinity. -/
theorem value_surjective (hx : Nonconstant k x) :
    Function.Surjective (fun P : Place k F ↦ P.value x) := by
  intro a
  obtain ⟨P, h⟩ := exists_coeff_pos (D := fiberDiv x a)
    (by rw [deg_fiberDiv]; exact_mod_cast hx.fdeg_pos)
  exact ⟨P, hx.fiberDiv_pos.mp h⟩

/-- Every value is attained at some place of a nonconstant function. -/
theorem exists_value (hx : Nonconstant k x) (a : Option k) : ∃ P : Place k F, P.value x = a :=
  hx.value_surjective a

end Nonconstant

/-- A curve function field over an algebraically closed field has infinitely many places. -/
instance instInfinitePlace [DivisorTheory.{u, v} k] [IsCurve k F] [IsAlgClosed k] :
    Infinite (Place k F) := by
  obtain ⟨x, hx⟩ := exists_nonconstant (k := k) F
  exact Infinite.of_surjective _ hx.value_surjective

end AbcDConjecture.Vojta.Unbounded.Four
