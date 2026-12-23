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
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.Ring

/-!
# Orders, regular functions, and residues at a place

The order laws and the valuation ring are available for any `Place k F`. Residue arithmetic
uses `PlaceTheory k` on a curve to ensure that every regular function has a residue in `k`.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.Place

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
variable (P : Place k F) {x y : F}

attribute [simp] ord_zero ord_algebraMap

/-- The orders of functions determine the place. -/
@[ext (iff := false)] theorem ext {P Q : Place k F} (h : ∀ z, P.ord z = Q.ord z) :
    P = Q := by
  cases P
  cases Q
  congr
  exact funext h

/-- The constant function `1` has order zero. -/
@[simp] theorem ord_one : P.ord 1 = 0 := by simpa using P.ord_algebraMap 1

/-- Multiplication by a nonzero constant does not change the order. -/
theorem ord_C_mul {a : k} (ha : a ≠ 0) (x : F) :
    P.ord (algebraMap k F a * x) = P.ord x := by
  by_cases h : x = 0
  · simp [h]
  rw [P.ord_mul ((map_ne_zero _).mpr ha) h, P.ord_algebraMap, zero_add]

/-- Nonzero scalar multiplication preserves the order. -/
theorem ord_smul {a : k} (ha : a ≠ 0) (x : F) : P.ord (a • x) = P.ord x := by
  simpa only [Algebra.smul_def] using P.ord_C_mul ha x

/-- Negating a function preserves the order. -/
@[simp] theorem ord_neg (x : F) : P.ord (-x) = P.ord x := by
  simpa using P.ord_C_mul (a := -1) (by simp) x

/-- Inversion negates the order. -/
@[simp] theorem ord_inv (x : F) : P.ord x⁻¹ = -P.ord x := by
  by_cases h : x = 0
  · simp [h]
  have := P.ord_mul h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, ord_one] at this
  omega

/-- For nonzero functions, the order of the quotient is the difference of their orders. -/
theorem ord_div (hx : x ≠ 0) (hy : y ≠ 0) :
    P.ord (x / y) = P.ord x - P.ord y := by
  rw [div_eq_mul_inv, P.ord_mul hx (inv_ne_zero hy), ord_inv, sub_eq_add_neg]

/-- The order of a natural power scales by the exponent. -/
theorem ord_pow (x : F) (n : ℕ) : P.ord (x ^ n) = n * P.ord x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ, P.ord_mul (pow_ne_zero _ h) h, ih, Nat.cast_succ, add_mul, one_mul]

/-- The order of an integer power scales by the exponent. -/
theorem ord_zpow (x : F) (n : ℤ) : P.ord (x ^ n) = n * P.ord x := by
  cases n with
  | ofNat n => simpa using P.ord_pow x n
  | negSucc n => rw [zpow_negSucc, ord_inv, ord_pow, ← neg_mul]; rfl

/-- A function of nonzero order is nonzero. -/
theorem ne_zero_of_ord_ne (h : P.ord x ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h P.ord_zero

/-- Every integer occurs as the order of a nonzero function. -/
theorem exists_ord_eq (n : ℤ) : ∃ x : F, x ≠ 0 ∧ P.ord x = n := by
  obtain ⟨t, ht⟩ := P.exists_ord_one
  have ht' : t ≠ 0 := P.ne_zero_of_ord_ne (by omega)
  exact ⟨t ^ n, zpow_ne_zero _ ht', by rw [ord_zpow, ht, mul_one]⟩

/-- The valuation inequality for a nonzero difference. -/
theorem min_ord_sub_le (h : x - y ≠ 0) :
    min (P.ord x) (P.ord y) ≤ P.ord (x - y) := by
  rw [sub_eq_add_neg] at h ⊢
  simpa only [ord_neg] using P.min_ord_le h

/-- Functions of distinct orders cannot cancel in a sum. -/
theorem add_ne_zero_of_ord_ne (h : P.ord x ≠ P.ord y) : x + y ≠ 0 := by
  intro h0
  exact h (by rw [eq_neg_of_add_eq_zero_left h0, ord_neg])

/-- A nonzero summand of strictly smaller order determines the order of the sum. -/
theorem ord_add_of_lt (hx : x ≠ 0) (hlt : P.ord x < P.ord y) :
    P.ord (x + y) = P.ord x := by
  have := P.min_ord_le (P.add_ne_zero_of_ord_ne hlt.ne)
  have hx' : x + y - y ≠ 0 := by simpa using hx
  have h := P.min_ord_sub_le hx'
  rw [add_sub_cancel_right] at h
  omega

/-- If the nonzero minuend has lower order, it determines the order of the difference. -/
theorem ord_sub_of_lt (hx : x ≠ 0) (hlt : P.ord x < P.ord y) :
    P.ord (x - y) = P.ord x := by
  rw [sub_eq_add_neg]
  exact P.ord_add_of_lt hx (by rwa [ord_neg])

/-! ## Valuation ring -/

/-- Zero is regular at every place. -/
@[simp] theorem reg_zero : P.Reg 0 := P.ord_zero.ge

/-- Ground-field constants are regular at every place. -/
@[simp] theorem reg_algebraMap (a : k) : P.Reg (algebraMap k F a) :=
  (P.ord_algebraMap a).ge

/-- One is regular at every place. -/
@[simp] theorem reg_one : P.Reg 1 := P.ord_one.ge

/-- Regular functions are closed under addition. -/
theorem reg_add (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x + y) := by
  by_cases h : x + y = 0
  · simp [h]
  exact (le_min hx hy).trans (P.min_ord_le h)

/-- Regular functions are closed under multiplication. -/
theorem reg_mul (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x * y) := by
  by_cases h : x * y = 0
  · simp [h]
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
  rw [Reg, P.ord_mul h1 h2]
  exact add_nonneg hx hy

/-- Negation preserves regularity. -/
@[simp] theorem reg_neg : P.Reg (-x) ↔ P.Reg x := by simp [Reg]

/-- Regular functions are closed under subtraction. -/
theorem reg_sub (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x - y) := by
  rw [sub_eq_add_neg]
  exact P.reg_add hx (P.reg_neg.mpr hy)

/-- An inverse is regular exactly when the original function has nonpositive order. -/
theorem reg_inv_iff : P.Reg x⁻¹ ↔ P.ord x ≤ 0 := by simp [Reg]

/-- A quotient of nonzero functions is regular exactly when the numerator's order is at least
that of the denominator. -/
theorem reg_div_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    P.Reg (x / y) ↔ P.ord y ≤ P.ord x := by
  rw [Reg, P.ord_div hx hy, sub_nonneg]

/-- The ground-field subalgebra of functions regular at the place. -/
def O : Subalgebra k F where
  carrier := {x | P.Reg x}
  zero_mem' := P.reg_zero
  one_mem' := P.reg_one
  mul_mem' := P.reg_mul
  add_mem' := P.reg_add
  algebraMap_mem' := P.reg_algebraMap

/-- The valuation subring of functions regular at the place. -/
def valSub : ValuationSubring F where
  toSubring := P.O.toSubring
  mem_or_inv_mem' x := (le_total 0 (P.ord x)).imp id P.reg_inv_iff.mpr

/-- Membership in the regular-function subalgebra is regularity. -/
theorem mem_O : x ∈ P.O ↔ P.Reg x := .rfl

/-- Membership in the valuation subring is regularity. -/
theorem mem_valSub : x ∈ P.valSub ↔ P.Reg x := .rfl

/-- The valuation subring is proper, since some function has order `-1`. -/
theorem valSub_ne_top : P.valSub ≠ ⊤ := by
  obtain ⟨z, -, hz⟩ := P.exists_ord_eq (-1)
  intro h
  have : z ∈ P.valSub := by rw [h]; trivial
  rw [mem_valSub, Reg, hz] at this
  omega

/-- Natural powers of a regular function are regular. -/
theorem reg_pow (hx : P.Reg x) (n : ℕ) : P.Reg (x ^ n) :=
  P.O.pow_mem hx n

/-- Evaluating a ground-field polynomial at a regular function gives a regular function. -/
theorem reg_aeval (hx : P.Reg x) (p : Polynomial k) : P.Reg (Polynomial.aeval x p) :=
  (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (P.mem_O.mpr hx)))
    (Polynomial.aeval_mem_adjoin_singleton k x)

variable {ι : Type*}

/-- A finite sum of regular functions is regular. -/
theorem reg_sum {s : Finset ι} {f : ι → F} (hf : ∀ i ∈ s, P.Reg (f i)) :
    P.Reg (∑ i ∈ s, f i) := P.O.sum_mem hf

/-- Evaluating a multivariate polynomial at regular functions gives a regular function. -/
theorem reg_mv {f : ι → F} (hf : ∀ i, P.Reg (f i)) (p : MvPolynomial ι k) :
    P.Reg (MvPolynomial.aeval f p) := by
  let g : ι → P.O := fun i => ⟨f i, hf i⟩
  change P.Reg (MvPolynomial.aeval (fun i => P.O.val (g i)) p)
  rw [← MvPolynomial.comp_aeval_apply]
  exact (MvPolynomial.aeval g p).property

/-- A function integral over a subalgebra of regular functions is regular. -/
theorem reg_of_isIntegral {S : Subalgebra k F} (h : S ≤ P.O) (hx : IsIntegral S x) :
    P.Reg x := by
  have hint : IsIntegral P.O x :=
    RingHom.IsIntegralElem.of_comp (f := (Subalgebra.inclusion h).toRingHom)
      (g := algebraMap P.O F) hx
  change IsIntegral P.valSub x at hint
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact z.property

/-! ## Vanishing and residue -/

/-- The zero function vanishes at every place. -/
@[simp] theorem van_zero : P.Van 0 := .inl rfl

/-- A nonzero function vanishes exactly when its order is positive. -/
theorem van_iff (hx : x ≠ 0) : P.Van x ↔ 0 < P.ord x :=
  or_iff_right hx

/-- A function that vanishes is regular. -/
theorem reg_of_van (hx : P.Van x) : P.Reg x := by
  rcases hx with rfl | hx
  · exact P.reg_zero
  exact hx.le

/-- Vanishing functions are closed under addition. -/
theorem van_add (hx : P.Van x) (hy : P.Van y) : P.Van (x + y) := by
  by_cases hx0 : x = 0
  · simpa [hx0] using hy
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  by_cases h : x + y = 0
  · exact .inl h
  exact .inr ((lt_min ((P.van_iff hx0).mp hx) ((P.van_iff hy0).mp hy)).trans_le
    (P.min_ord_le h))

/-- A vanishing function times a regular function still vanishes. -/
theorem van_mul (hx : P.Reg x) (hy : P.Van y) : P.Van (x * y) := by
  by_cases h : x * y = 0
  · exact .inl h
  obtain ⟨hx', hy'⟩ := mul_ne_zero_iff.mp h
  refine .inr ?_
  rw [P.ord_mul hx' hy']
  exact add_pos_of_nonneg_of_pos hx ((P.van_iff hy').mp hy)

/-- Negation preserves vanishing. -/
@[simp] theorem van_neg : P.Van (-x) ↔ P.Van x := by simp [Van]

/-- Vanishing functions are closed under subtraction. -/
theorem van_sub (hx : P.Van x) (hy : P.Van y) : P.Van (x - y) := by
  rw [sub_eq_add_neg]
  exact P.van_add hx (P.van_neg.mpr hy)

variable {a : k}

/-- A ground-field constant vanishes exactly when it is zero. -/
@[simp] theorem van_algebraMap : P.Van (algebraMap k F a) ↔ a = 0 := by simp [Van]

/-- A function differing from a constant by a vanishing function is regular. -/
theorem reg_of_van_sub (h : P.Van (x - algebraMap k F a)) : P.Reg x := by
  simpa using P.reg_add (P.reg_of_van h) (P.reg_algebraMap a)

/-- If a function differs from a constant by a vanishing function, its residue is that constant. -/
theorem res_eq_of_van_sub (h : P.Van (x - algebraMap k F a)) : P.res x = a := by
  have h' : P.Van (x - algebraMap k F (P.res x)) := by
    rw [res, ite_eq_left (P.reg_of_van_sub h)]
    exact Classical.epsilon_spec (p := fun b => P.Van (x - algebraMap k F b)) ⟨a, h⟩
  rw [← sub_eq_zero, ← P.van_algebraMap, map_sub]
  simpa using P.van_sub h h'

/-- The residue of a ground-field constant is itself. -/
@[simp] theorem res_algebraMap (a : k) : P.res (algebraMap k F a) = a :=
  P.res_eq_of_van_sub (by simp)

/-- The residue of zero is zero. -/
@[simp] theorem res_zero : P.res 0 = 0 := by simpa using P.res_algebraMap 0

/-- The residue of one is one. -/
@[simp] theorem res_one : P.res 1 = 1 := by simpa using P.res_algebraMap 1

/-- At a regular place the value is the finite value given by the residue. -/
theorem value_eq_some (hx : P.Reg x) : P.value x = some (P.res x) :=
  ite_eq_left hx

/-- A function has value at infinity exactly when it has negative order. -/
@[simp] theorem value_eq_none_iff : P.value x = none ↔ P.ord x < 0 := by
  simp [value]

/-- A given finite value is equivalent to regularity with the prescribed residue. -/
theorem value_eq_some_iff : P.value x = some a ↔ P.Reg x ∧ P.res x = a := by
  by_cases h : 0 ≤ P.ord x <;> simp [value, Reg, h]

/-- Every place gives a constant function its constant value. -/
@[simp] theorem value_algebraMap (a : k) : P.value (algebraMap k F a) = some a := by
  simp [value_eq_some_iff]

/-- By convention the residue at a pole is zero. -/
theorem res_eq_zero_of_not_reg (hx : ¬ P.Reg x) : P.res x = 0 := ite_eq_right hx

/-- A function of nonzero residue is regular. -/
theorem reg_of_res_ne (hx : P.res x ≠ 0) : P.Reg x :=
  of_not_not fun h => hx (P.res_eq_zero_of_not_reg h)

section ResidueArithmetic

variable [PlaceTheory.{u, v} k] [IsCurve k F]

/-- Subtracting the residue from a regular function gives a vanishing function. -/
theorem van_sub_res (hx : P.Reg x) : P.Van (x - algebraMap k F (P.res x)) := by
  rw [res, ite_eq_left hx]
  exact Classical.epsilon_spec (PlaceTheory.residue P hx)

/-- A regular function has residue `a` exactly when subtracting `a` gives a vanishing function. -/
theorem res_eq_iff (hx : P.Reg x) :
    P.res x = a ↔ P.Van (x - algebraMap k F a) :=
  ⟨by rintro rfl; exact P.van_sub_res hx, P.res_eq_of_van_sub⟩

/-- A function has finite value `a` exactly when subtracting `a` gives a vanishing function. -/
theorem value_eq_iff_van :
    P.value x = some a ↔ P.Van (x - algebraMap k F a) := by
  rw [value_eq_some_iff]
  exact ⟨fun ⟨hx, h⟩ => (P.res_eq_iff hx).mp h,
    fun h => ⟨P.reg_of_van_sub h, P.res_eq_of_van_sub h⟩⟩

/-- A regular function has zero residue exactly when it vanishes. -/
theorem res_eq_zero_iff (hx : P.Reg x) : P.res x = 0 ↔ P.Van x := by
  rw [P.res_eq_iff hx, map_zero, sub_zero]

/-- Taking residues of regular functions commutes with addition. -/
theorem res_add (hx : P.Reg x) (hy : P.Reg y) :
    P.res (x + y) = P.res x + P.res y := by
  apply P.res_eq_of_van_sub
  rw [map_add, add_sub_add_comm]
  exact P.van_add (P.van_sub_res hx) (P.van_sub_res hy)

/-- Taking residues of regular functions commutes with multiplication. -/
theorem res_mul (hx : P.Reg x) (hy : P.Reg y) :
    P.res (x * y) = P.res x * P.res y := by
  apply P.res_eq_of_van_sub
  let a := algebraMap k F (P.res x)
  let b := algebraMap k F (P.res y)
  rw [map_mul]
  change P.Van (x * y - a * b)
  rw [show x * y - a * b = x * (y - b) + b * (x - a) by ring]
  exact P.van_add (P.van_mul hx (P.van_sub_res hy))
    (P.van_mul (P.reg_algebraMap _) (P.van_sub_res hx))

/-- The ground-field algebra homomorphism taking regular functions to their residues. -/
def resHom : P.O →ₐ[k] k where
  toFun z := P.res z
  map_zero' := P.res_zero
  map_one' := P.res_one
  map_add' z w := P.res_add z.property w.property
  map_mul' z w := P.res_mul z.property w.property
  commutes' := P.res_algebraMap

/-- Applying the residue homomorphism computes the residue of the underlying function. -/
@[simp] theorem resHom_apply (z : P.O) : P.resHom z = P.res z := rfl

/-- A nonzero residue is equivalent to being a nonzero function of order zero. -/
theorem res_ne_zero_iff : P.res x ≠ 0 ↔ x ≠ 0 ∧ P.ord x = 0 := by
  constructor
  · intro h
    have hx := P.reg_of_res_ne h
    rw [Ne, P.res_eq_zero_iff hx, Van, not_or] at h
    exact ⟨h.1, le_antisymm (not_lt.mp h.2) hx⟩
  · rintro ⟨hx, he⟩
    rw [Ne, P.res_eq_zero_iff he.ge, P.van_iff hx, he]
    exact lt_irrefl _

/-- Taking residues commutes with negation, including at poles. -/
@[simp] theorem res_neg (x : F) : P.res (-x) = -P.res x := by
  by_cases hx : P.Reg x
  · exact map_neg P.resHom ⟨x, hx⟩
  rw [P.res_eq_zero_of_not_reg (mt P.reg_neg.mp hx),
    P.res_eq_zero_of_not_reg hx, neg_zero]

/-- Taking residues of regular functions commutes with subtraction. -/
theorem res_sub (hx : P.Reg x) (hy : P.Reg y) :
    P.res (x - y) = P.res x - P.res y :=
  map_sub P.resHom ⟨x, hx⟩ ⟨y, hy⟩

/-- Taking residues commutes with inversion, using the zero convention for poles. -/
@[simp] theorem res_inv (x : F) : P.res x⁻¹ = (P.res x)⁻¹ := by
  by_cases hx : P.res x = 0
  · rw [hx, inv_zero]
    by_contra h
    exact ((P.res_ne_zero_iff).mpr (by simpa using P.res_ne_zero_iff.mp h)) hx
  obtain ⟨hx', he⟩ := P.res_ne_zero_iff.mp hx
  apply eq_inv_of_mul_eq_one_left
  rw [← P.res_mul (P.reg_inv_iff.mpr he.le) he.ge, inv_mul_cancel₀ hx', res_one]

/-- Residues commute with division when the numerator and the inverse denominator are regular. -/
theorem res_div (hx : P.Reg x) (hy : P.ord y ≤ 0) :
    P.res (x / y) = P.res x / P.res y := by
  rw [div_eq_mul_inv, P.res_mul hx (P.reg_inv_iff.mpr hy), res_inv, div_eq_mul_inv]

/-- Taking residues commutes with natural powers, including at poles. -/
theorem res_pow (x : F) (n : ℕ) : P.res (x ^ n) = P.res x ^ n := by
  by_cases hx : P.Reg x
  · exact map_pow P.resHom ⟨x, hx⟩ n
  rcases n with _ | n
  · simp
  rw [P.res_eq_zero_of_not_reg hx, zero_pow (Nat.succ_ne_zero _)]
  apply P.res_eq_zero_of_not_reg
  rw [Reg, ord_pow, not_le]
  exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.succ_pos _)) (not_le.mp hx)

/-- Evaluation of a polynomial at a regular function commutes with taking its residue. -/
theorem res_aeval (hx : P.Reg x) (p : Polynomial k) :
    P.res (Polynomial.aeval x p) = p.eval (P.res x) := by
  let z : P.O := ⟨x, hx⟩
  change P.res (Polynomial.aeval (P.O.val z) p) = _
  rw [Polynomial.aeval_algHom_apply]
  exact (Polynomial.aeval_algHom_apply P.resHom z p).symm

/-- Evaluation of a multivariate polynomial at regular functions commutes with taking residues. -/
theorem res_mv {f : ι → F} (hf : ∀ i, P.Reg (f i)) (p : MvPolynomial ι k) :
    P.res (MvPolynomial.aeval f p) = MvPolynomial.eval (P.res ∘ f) p := by
  let g : ι → P.O := fun i => ⟨f i, hf i⟩
  change P.res (MvPolynomial.aeval (fun i => P.O.val (g i)) p) = _
  rw [← MvPolynomial.comp_aeval_apply, ← MvPolynomial.aeval_eq_eval]
  exact MvPolynomial.comp_aeval_apply g P.resHom p

/-- Taking residues commutes with a finite sum of regular functions. -/
theorem res_sum {s : Finset ι} {f : ι → F} (hf : ∀ i ∈ s, P.Reg (f i)) :
    P.res (∑ i ∈ s, f i) = ∑ i ∈ s, P.res (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    have hi := hf i (Finset.mem_insert_self ..)
    have hs := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert h, Finset.sum_insert h, P.res_add hi (P.reg_sum hs), ih hs]

end ResidueArithmetic

/-- If every function regular at `P` is regular at `Q`, then the two places coincide. -/
theorem ext_of_reg_imp {P Q : Place k F} (h : ∀ z, P.Reg z → Q.Reg z) : P = Q := by
  obtain ⟨t, ht0, ht⟩ := P.exists_ord_eq 1
  have scale (z : F) : Q.ord z = P.ord z * Q.ord t := by
    by_cases hz : z = 0
    · simp [hz]
    let y := z / (t ^ P.ord z)
    have htz := zpow_ne_zero (P.ord z) ht0
    have py : P.ord y = 0 := by
      rw [show y = _ / _ from rfl, P.ord_div hz htz, ord_zpow, ht, mul_one, sub_self]
    have qy := le_antisymm (Q.reg_inv_iff.mp (h _ (P.reg_inv_iff.mpr py.le))) (h _ py.ge)
    unfold y at qy
    rw [Q.ord_div hz htz, ord_zpow, sub_eq_zero] at qy
    exact qy
  obtain ⟨w, hw⟩ := Q.exists_ord_one
  have htq : Q.ord t = 1 := by
    have hd : Q.ord t ∣ 1 := ⟨P.ord w, by rw [mul_comm, ← scale, hw]⟩
    have hq : 0 ≤ Q.ord t := h _ (by rw [Reg, ht]; decide)
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with hh | hh <;> omega
  exact ext fun z => by rw [scale z, htq, mul_one]

end AbcDConjecture.Vojta.Unbounded.Four.Place
