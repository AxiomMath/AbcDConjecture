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
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Preorder.Finsupp
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Lattice
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Data.Finsupp.Weight

/-!
# Divisor arithmetic

The degree of an effective divisor bounds its coefficients and the size of its support.
Finite support for orders makes principal divisors and pole divisors computable coefficientwise.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four

open Filter
open scoped BigOperators

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  {D E : Divisor k F} {P : Place k F} {x y : F}

/-! ## Degree and effective divisors -/

/-- The degree of a divisor is the sum of its coefficients on its support. -/
theorem deg_apply (D : Divisor k F) : deg D = ∑ P ∈ D.support, D P := rfl

/-- A finite superset of the support gives the same degree sum. -/
theorem deg_eq_sum (D : Divisor k F) {s : Finset (Place k F)} (h : D.support ⊆ s) :
    deg D = ∑ P ∈ s, D P :=
  D.sum_of_support_subset h (fun _ n ↦ n) fun _ _ ↦ rfl

/-- A divisor concentrated at one place has degree equal to its coefficient. -/
@[simp] theorem deg_single (P : Place k F) (n : ℤ) :
    deg (Finsupp.single P n) = n := Finsupp.degree_single P n

/-- Comparing a singleton divisor to an effective divisor only tests one coefficient. -/
theorem single_le_divisor (h : 0 ≤ D) {n : ℤ} :
    Finsupp.single P n ≤ D ↔ n ≤ D P := by
  classical
  refine ⟨fun hle ↦ by simpa using hle P, fun hle Q ↦ ?_⟩
  by_cases hQP : Q = P
  · simpa [hQP]
  · simpa [Finsupp.single_eq_of_ne hQP] using h Q

/-- Effective divisors have nonnegative degree. -/
theorem deg_nonneg (h : 0 ≤ D) : 0 ≤ deg D :=
  Finsupp.sum_nonneg fun P _ ↦ h P

/-- Degree is monotone for the coefficientwise order. -/
theorem deg_mono (h : D ≤ E) : deg D ≤ deg E := by
  rw [← sub_nonneg, ← map_sub]
  exact deg_nonneg (sub_nonneg.mpr h)

/-- Each coefficient of an effective divisor is bounded by its degree. -/
theorem coeff_le_deg (h : 0 ≤ D) (P : Place k F) : D P ≤ deg D := by
  rw [← deg_single P (D P)]
  exact deg_mono ((single_le_divisor h).mpr le_rfl)

/-- The only effective divisor of degree zero is zero. -/
theorem deg_eq_zero_iff (h : 0 ≤ D) : deg D = 0 ↔ D = 0 := by
  refine ⟨fun he ↦ le_antisymm (fun P ↦ (coeff_le_deg h P).trans he.le) h, ?_⟩
  rintro rfl
  exact map_zero _

/-- Comparable divisors of the same degree are equal. -/
theorem eq_of_le_of_deg_eq (h : D ≤ E) (he : deg D = deg E) : D = E := by
  have hzero : deg (E - D) = 0 := by rw [map_sub, he, sub_self]
  exact (sub_eq_zero.mp ((deg_eq_zero_iff (sub_nonneg.mpr h)).mp hzero)).symm

/-- The number of places in the support of an effective divisor is at most its degree. -/
theorem support_card_le_deg (h : 0 ≤ D) : (D.support.card : ℤ) ≤ deg D := by
  calc
    _ = ∑ _P ∈ D.support, (1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun P hp ↦
      Int.add_one_le_iff.mpr (lt_of_le_of_ne' (h P) (Finsupp.mem_support_iff.mp hp))

/-- A divisor of positive degree has a positive coefficient. -/
theorem exists_coeff_pos (h : 0 < deg D) : ∃ P, 0 < D P := by
  by_contra! hn
  have hle : D ≤ 0 := hn
  exact (not_lt.mpr (by simpa using deg_mono hle)) h

/-- Induction on effective divisors by adding one place at a time. -/
theorem divisor_nonneg_induction {M : Divisor k F → Prop} (zero : M 0)
    (add : ∀ D, 0 ≤ D → M D → ∀ P, M (D + Finsupp.single P 1)) :
    ∀ D, 0 ≤ D → M D := by
  intro D
  induction D using (measure (fun D : Divisor k F ↦ (deg D).toNat)).wf.induction with
  | h D ih =>
    intro hD
    rcases (deg_nonneg hD).eq_or_lt with he | hp
    · rwa [(deg_eq_zero_iff hD).mp he.symm]
    obtain ⟨P, hP⟩ := exists_coeff_pos hp
    let E := D - Finsupp.single P 1
    have hE : 0 ≤ E := sub_nonneg.mpr ((single_le_divisor hD).mpr (by omega))
    have hlt : (deg E).toNat < (deg D).toNat := by
      rw [show deg E = _ from map_sub .., deg_single]
      omega
    simpa only [E, sub_add_cancel] using add E hE (ih E hlt hE) P

/-- Pole divisors are effective. -/
theorem poles_nonneg (x : F) : 0 ≤ poles (k := k) x := le_sup_right

/-- The degree of a pole divisor is the degree of the function. -/
theorem deg_poles (x : F) : deg (poles (k := k) x) = fdeg (k := k) x :=
  (Int.toNat_of_nonneg (deg_nonneg (poles_nonneg x))).symm

/-- Bounding a pole divisor by an effective divisor amounts to bounding the negative divisor. -/
theorem poles_le_iff (hD : 0 ≤ D) : poles x ≤ D ↔ -divs x ≤ D := by
  simp [poles, hD]

section

variable [FinitenessOfSupport.{u, v} k] [IsCurve k F]

/-! ## Principal divisors -/

/-- A function has order zero at all but finitely many places. -/
theorem eventually_ord_eq_zero (x : F) : ∀ᶠ P : Place k F in cofinite, P.ord x = 0 :=
  FinitenessOfSupport.finite x

/-- A function is regular at all but finitely many places. -/
theorem eventually_reg (x : F) : ∀ᶠ P : Place k F in cofinite, P.Reg x :=
  (eventually_ord_eq_zero x).mono fun _ h ↦ h.ge

/-- A nonzero function has nonzero residue at all but finitely many places. -/
theorem eventually_res_ne_zero (hx : x ≠ 0) :
    ∀ᶠ P : Place k F in cofinite, P.res x ≠ 0 :=
  (eventually_ord_eq_zero x).mono fun P h ↦ P.res_ne_zero_iff.mpr ⟨hx, h⟩

/-- The coefficient of a principal divisor is the order of the function at the place. -/
@[simp] theorem divs_apply (x : F) (P : Place k F) : divs x P = P.ord x :=
  Classical.epsilon_spec (p := fun D : Divisor k F ↦ ∀ P, D P = P.ord x)
    ⟨Finsupp.ofSupportFinite _ (FinitenessOfSupport.finite x), fun _ ↦ rfl⟩ P

/-- A constant has zero principal divisor. -/
@[simp] theorem divs_algebraMap (a : k) : divs (k := k) (algebraMap k F a) = 0 :=
  Finsupp.ext fun _ ↦ by simp

/-- The zero function has zero divisor by convention. -/
@[simp] theorem divs_zero : divs (k := k) (0 : F) = 0 := by
  simpa using divs_algebraMap (F := F) (0 : k)

/-- The unit function has zero divisor. -/
@[simp] theorem divs_one : divs (k := k) (1 : F) = 0 := by
  simpa using divs_algebraMap (F := F) (1 : k)

/-- The divisor of a product of nonzero functions is the sum of their divisors. -/
theorem divs_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    divs (k := k) (x * y) = divs x + divs y :=
  Finsupp.ext fun P ↦ by simp [P.ord_mul hx hy]

/-- Negating a function preserves its divisor. -/
@[simp] theorem divs_neg (x : F) : divs (k := k) (-x) = divs x :=
  Finsupp.ext fun _ ↦ by simp

/-- Inverting a function negates its divisor. -/
@[simp] theorem divs_inv (x : F) : divs (k := k) x⁻¹ = -divs x :=
  Finsupp.ext fun _ ↦ by simp

/-- The divisor of a quotient of nonzero functions is the difference of their divisors. -/
theorem divs_div (hx : x ≠ 0) (hy : y ≠ 0) :
    divs (k := k) (x / y) = divs x - divs y := by
  rw [div_eq_mul_inv, divs_mul hx (inv_ne_zero hy), divs_inv, sub_eq_add_neg]

/-! ## Pole divisors -/

/-- The pole multiplicity is the negative part of the order. -/
theorem poles_apply (x : F) (P : Place k F) : poles x P = max (-P.ord x) 0 := by
  simp [poles]

/-- At a pole, the pole multiplicity is the negative of the order. -/
theorem poles_apply_of_neg (h : P.ord x < 0) : poles x P = -P.ord x := by
  rw [poles_apply, max_eq_left (neg_nonneg.mpr h.le)]

/-- The pole coefficient is zero exactly when the function is regular there. -/
@[simp] theorem poles_apply_eq_zero : poles x P = 0 ↔ P.Reg x := by
  rw [poles_apply, max_eq_right_iff, neg_nonpos]

/-- Positive pole multiplicity is equivalent to negative order. -/
@[simp] theorem poles_apply_pos : 0 < poles x P ↔ P.ord x < 0 := by
  simp [poles_apply]

/-- A constant has no poles. -/
@[simp] theorem poles_algebraMap (a : k) : poles (k := k) (algebraMap k F a) = 0 := by
  simp [poles]

/-- The zero function has no poles. -/
@[simp] theorem poles_zero : poles (k := k) (0 : F) = 0 := by simp [poles]

/-- The unit function has no poles. -/
@[simp] theorem poles_one : poles (k := k) (1 : F) = 0 := by simp [poles]

/-- Negating a function preserves its pole divisor. -/
@[simp] theorem poles_neg (x : F) : poles (k := k) (-x) = poles x := by simp [poles]

/-- Inverting a function adds its principal divisor to its pole divisor. -/
theorem poles_inv (x : F) : poles (k := k) x⁻¹ = poles x + divs x := by
  simp [poles, sup_add, sup_comm]

/-- Each pole multiplicity of a sum is at most the maximum for the summands. -/
theorem poles_add_le (x y : F) : poles (k := k) (x + y) ≤ poles x ⊔ poles y := by
  have h : 0 ≤ poles (k := k) x ⊔ poles y := (poles_nonneg x).trans le_sup_left
  by_cases hxy : x + y = 0
  · simpa [hxy]
  rw [poles_le_iff h]
  intro P
  rw [Finsupp.neg_apply, divs_apply, Finsupp.sup_apply, poles_apply, poles_apply]
  have := P.min_ord_le hxy
  omega

/-- The pole divisor of a product is bounded by the sum of pole divisors. -/
theorem poles_mul_le (x y : F) : poles (k := k) (x * y) ≤ poles x + poles y := by
  have h := add_nonneg (poles_nonneg (k := k) x) (poles_nonneg (k := k) y)
  by_cases hxy : x * y = 0
  · simpa [hxy]
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  rw [poles_le_iff h, divs_mul hx hy, neg_add]
  exact add_le_add le_sup_left le_sup_left

/-- Adding a constant does not change the poles. -/
@[simp] theorem poles_add_C (x : F) (a : k) :
    poles (k := k) (x + algebraMap k F a) = poles x := by
  have hle (y : F) (b : k) : poles (k := k) (y + algebraMap k F b) ≤ poles y := by
    refine (poles_add_le _ _).trans (sup_le le_rfl ?_)
    rw [poles_algebraMap]
    exact poles_nonneg y
  refine le_antisymm (hle x a) ?_
  simpa only [map_neg, add_neg_cancel_right] using hle (x + algebraMap k F a) (-a)

/-- Subtracting a constant does not change the poles. -/
@[simp] theorem poles_sub_C (x : F) (a : k) :
    poles (k := k) (x - algebraMap k F a) = poles x := by
  rw [sub_eq_add_neg, ← map_neg, poles_add_C]

/-- Multiplication by a nonzero constant does not change the poles. -/
theorem poles_C_mul {a : k} (ha : a ≠ 0) (x : F) :
    poles (k := k) (algebraMap k F a * x) = poles x :=
  Finsupp.ext fun P ↦ by simp [poles_apply, P.ord_C_mul ha]

/-- Taking a natural power scales the pole divisor by the exponent. -/
theorem poles_pow (x : F) (n : ℕ) : poles (k := k) (x ^ n) = n • poles x :=
  Finsupp.ext fun P ↦ by
    rw [poles_apply, P.ord_pow, Finsupp.smul_apply, poles_apply, nsmul_eq_mul,
      mul_max_of_nonneg _ _ (Int.natCast_nonneg n), mul_zero, mul_neg]

end

end AbcDConjecture.Vojta.Unbounded.Four
