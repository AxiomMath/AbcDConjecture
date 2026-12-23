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
public import Mathlib.Data.Finsupp.Single
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Fiber
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.RiemannSpace
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Functions filtered by pole order at one place

Functions in the same exact pole order can be combined to cancel the leading pole:
subtract the ratio of their leading coefficients, computed as the residue of their quotient.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.LowGenus

universe u v

open scoped IntermediateField

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-- Regular off `O`, with at most a pole of order `n` there. -/
structure Below (O : Place k F) (n : ℕ) (x : F) : Prop where
  /-- The lower bound on the order at `O`. -/
  bound : -(n : ℤ) ≤ O.ord x
  /-- Regularity away from `O`. -/
  reg {P} : P ≠ O → P.Reg x

/-- A nonzero function regular off `O`, with exact order `-n` there. -/
structure Leading (O : Place k F) (n : ℕ) (x : F) : Prop extends Below O n x where
  /-- The function is nonzero. -/
  ne : x ≠ 0
  /-- The order at `O` is exactly `-n`. -/
  ord : O.ord x = -(n : ℤ)

variable {O : Place k F} {x y : F} {m n : ℕ}

/-- Zero lies in every pole filtration step. -/
lemma Below.zero : Below O n 0 := ⟨by simp, fun _ => Place.reg_zero _⟩

/-- The pointwise lower order bound for a function in the pole filtration. -/
lemma Below.bound_at (h : Below O n x) (P : Place k F) :
    -Finsupp.single O (n : ℤ) P ≤ P.ord x := by
  by_cases e : P = O
  · simpa only [e, Finsupp.single_eq_same] using h.bound
  · rw [Finsupp.single_eq_of_ne e, neg_zero]
    exact h.reg e

/-- The pole filtration step is membership in the Riemann space of `nO`. -/
lemma below_iff : Below O n x ↔ x ∈ space (Finsupp.single O (n : ℤ)) := by
  rw [mem_space_iff]
  constructor
  · exact fun h => Or.inr h.bound_at
  · rintro (rfl | h)
    · exact .zero
    exact ⟨by simpa using h O, fun {P} e => by simpa [Finsupp.single_eq_of_ne e] using h P⟩

/-- Increasing the allowed pole order preserves the pole bound. -/
lemma Below.mono (h : Below O m x) (le : m ≤ n) : Below O n x :=
  ⟨(neg_le_neg (Int.ofNat_le.mpr le)).trans h.bound, h.reg⟩

/-- Constants lie in every pole filtration step. -/
lemma Below.const (c : k) : Below O n (algebraMap k F c) :=
  ⟨by simp, fun _ => Place.reg_algebraMap ..⟩

/-- The pole filtration step is closed under addition. -/
lemma Below.add (hx : Below O n x) (hy : Below O n y) : Below O n (x + y) :=
  below_iff.mpr (Submodule.add_mem _ (below_iff.mp hx) (below_iff.mp hy))

/-- The pole filtration step is closed under subtraction. -/
lemma Below.sub (hx : Below O n x) (hy : Below O n y) : Below O n (x - y) :=
  below_iff.mpr (Submodule.sub_mem _ (below_iff.mp hx) (below_iff.mp hy))

/-- Multiplication by a constant preserves the pole bound. -/
lemma Below.cmul (h : Below O n x) (c : k) : Below O n (algebraMap k F c * x) := by
  rw [← Algebra.smul_def, below_iff]
  exact Submodule.smul_mem _ c (below_iff.mp h)

/-- The pole bounds add under multiplication. -/
lemma Below.mul (hx : Below O m x) (hy : Below O n y) : Below O (m + n) (x * y) := by
  by_cases e : x * y = 0
  · rw [e]
    exact .zero
  obtain ⟨x0, y0⟩ := mul_ne_zero_iff.mp e
  refine ⟨?_, fun ne => Place.reg_mul _ (hx.reg ne) (hy.reg ne)⟩
  rw [O.ord_mul x0 y0, Nat.cast_add, neg_add]
  exact add_le_add hx.bound hy.bound

/-- A function in the zeroth pole filtration step is regular everywhere. -/
lemma Below.reg_all (h : Below O 0 x) (P : Place k F) : P.Reg x := by
  by_cases e : P = O
  · rw [e]
    simpa using h.bound
  · exact h.reg e

/-- Construct an exact pole bound from the order and regularity conditions. -/
lemma Leading.mk' (ne : x ≠ 0) (e : O.ord x = -(n : ℤ))
    (reg : ∀ {P}, P ≠ O → P.Reg x) : Leading O n x :=
  ⟨⟨e.ge, reg⟩, ne, e⟩

/-- A positive exact pole order implies the required nonvanishing. -/
lemma Leading.of_pos (e : O.ord x = -(n : ℤ)) (reg : ∀ {P}, P ≠ O → P.Reg x)
    (hn : 0 < n) : Leading O n x :=
  .mk' (O.ne_zero_of_ord_ne (by omega)) e reg

/-- The constant one has exact order zero. -/
lemma Leading.one : Leading O 0 1 :=
  .mk' one_ne_zero (by simp) (fun _ => Place.reg_one _)

/-- Exact pole orders add under multiplication. -/
lemma Leading.mul (hx : Leading O m x) (hy : Leading O n y) : Leading O (m + n) (x * y) :=
  ⟨hx.toBelow.mul hy.toBelow, mul_ne_zero hx.ne hy.ne,
    by rw [O.ord_mul hx.ne hy.ne, Nat.cast_add, neg_add, hx.ord, hy.ord]⟩

/-- Multiplying by a nonzero constant preserves exact pole order. -/
lemma Leading.cmul (h : Leading O n x) {c : k} (hc : c ≠ 0) :
    Leading O n (algebraMap k F c * x) :=
  ⟨h.toBelow.cmul c, mul_ne_zero ((map_ne_zero _).mpr hc) h.ne,
    (O.ord_C_mul hc x).trans h.ord⟩

/-- Taking a power multiplies the exact pole order by the exponent. -/
lemma Leading.pow (h : Leading O n x) (d : ℕ) : Leading O (d * n) (x ^ d) := by
  induction d with
  | zero => rw [zero_mul, pow_zero]; exact .one
  | succ d ih => rw [Nat.succ_mul, pow_succ]; exact ih.mul h

/-- Subtracting a term of lower pole order preserves the leading pole. -/
lemma Leading.sub (hx : Leading O n x) (hy : Below O m y) (lt : m < n) :
    Leading O n (x - y) := by
  refine .of_pos ?_ (fun ne => Place.reg_sub _ (hx.reg ne) (hy.reg ne)) (by omega)
  have l : O.ord x < O.ord y := by have := hx.ord; have := hy.bound; omega
  exact (O.ord_sub_of_lt hx.ne l).trans hx.ord

/-- Subtracting a constant preserves a positive exact pole order. -/
lemma Leading.shift (hx : Leading O n x) (c : k) (hn : 0 < n) :
    Leading O n (x - algebraMap k F c) :=
  hx.sub (.const _) hn

/-- A function of positive exact pole order is nonconstant. -/
lemma Leading.nonconstant (hx : Leading O n x) (hn : 0 < n) : Nonconstant k x :=
  O.nonconstant_of_ord_ne (by rw [hx.ord]; omega)

/-- A function of exact pole order `n + 1` cannot lie in the preceding step. -/
lemma Leading.not_below (hx : Leading O (n + 1) x) : ¬ Below O n x := by
  intro h
  have := hx.ord
  have := h.bound
  omega

/-- A function with pole bound `n + 1` but not of that exact order has pole bound `n`. -/
lemma Below.drop (hx : Below O (n + 1) x) (h : ¬ Leading O (n + 1) x) : Below O n x := by
  refine ⟨?_, hx.reg⟩
  by_contra! lt
  exact h (.of_pos (by have := hx.bound; omega) hx.reg (by omega))

section Cancellation

variable [PlaceTheory.{u, v} k] [IsCurve k F]

/-- Cancel the top pole by subtracting a suitable multiple of a function of exact pole order. -/
lemma Below.cancel (hx : Below O (n + 1) x) (hy : Leading O (n + 1) y) :
    ∃ c : k, Below O n (x - algebraMap k F c * y) := by
  have r : O.Reg (x / y) := by
    by_cases x0 : x = 0
    · simp [x0]
    rw [O.reg_div_iff x0 hy.ne, hy.ord]
    exact hx.bound
  obtain ⟨c, hc⟩ := PlaceTheory.residue O r
  refine ⟨c, (hx.sub (hy.toBelow.cmul c)).drop ?_⟩
  intro e
  rw [show x / y - algebraMap k F c = (x - algebraMap k F c * y) / y by
      rw [sub_div, mul_div_cancel_right₀ _ hy.ne],
    O.van_iff (div_ne_zero e.ne hy.ne), O.ord_div e.ne hy.ne, e.ord, hy.ord, sub_self] at hc
  exact lt_irrefl _ hc

/-- When both pole orders are exact, the coefficient used to cancel is nonzero. -/
lemma Leading.cancel (hx : Leading O (n + 1) x) (hy : Leading O (n + 1) y) :
    ∃ c : k, c ≠ 0 ∧ Below O n (x - algebraMap k F c * y) := by
  obtain ⟨c, hc⟩ := hx.toBelow.cancel hy
  exact ⟨c, fun e => hx.not_below (by simpa [e] using hc), hc⟩

end Cancellation

namespace Leading

/-- All poles of a leading function are concentrated at the selected place. -/
lemma poles_eq [FinitenessOfSupport.{u, v} k] [IsCurve k F] (h : Leading O n x) :
    poles x = Finsupp.single O (n : ℤ) :=
  poles_single_of_ord (Int.natCast_nonneg n) (below_iff.mp h.toBelow) h.ord

/-- A positive pole divisor supported at one place determines the exact pole order. -/
lemma of_poles [FinitenessOfSupport.{u, v} k] [IsCurve k F]
    (h : poles x = Finsupp.single O (n : ℤ)) (hn : 0 < n) : Leading O n x := by
  refine .of_pos ?_ ?_ hn
  · have e := poles_apply x O
    rw [h, Finsupp.single_eq_same] at e
    omega
  · intro P ne
    rw [← poles_apply_eq_zero, h, Finsupp.single_eq_of_ne ne]

/-- A function with one pole has degree equal to that pole order. -/
lemma degree [FinitenessOfSupport.{u, v} k] [IsCurve k F] (h : Leading O n x) :
    fdeg (k := k) x = n := by
  rw [fdeg, h.poles_eq, deg_single, Int.toNat_natCast]

/-- A positive exact pole order gives the degree over the field generated by the function. -/
lemma rank [DivisorTheory.{u, v} k] [IsCurve k F] (h : Leading O n x) (hn : 0 < n) :
    Module.finrank k⟮x⟯ F = n := by
  rw [← (h.nonconstant hn).fdeg_eq, h.degree]

/-- A pole attaining the full upper bound on the degree is the only pole. -/
lemma of_degree [FinitenessOfSupport.{u, v} k] [IsCurve k F]
    (h : O.ord x ≤ -(n : ℤ)) (h' : fdeg (k := k) x ≤ n) (hn : 0 < n) : Leading O n x := by
  have le : Finsupp.single O (n : ℤ) ≤ poles (k := k) x := by
    rw [single_le_divisor (poles_nonneg x), poles_apply]
    omega
  refine of_poles (eq_of_le_of_deg_eq le (le_antisymm (deg_mono le) ?_)).symm hn
  rw [deg_poles, deg_single]
  exact_mod_cast h'

/-- Every ground-field value occurs as the residue at a place other than the sole pole. -/
lemma exists_res [DivisorTheory.{u, v} k] [IsCurve k F] [IsAlgClosed k]
    (h : Leading O n x) (hn : 0 < n) (c : k) :
    ∃ P : Place k F, P ≠ O ∧ P.res x = c := by
  obtain ⟨P, hp⟩ := (h.nonconstant hn).exists_value (some c)
  obtain ⟨reg, e⟩ := P.value_eq_some_iff.mp hp
  exact ⟨P, by rintro rfl; rw [Place.Reg, h.ord] at reg; omega, e⟩

/-- Subtracting the finite residue gives a strictly positive order at that place. -/
lemma pos_of_res [PlaceTheory.{u, v} k] [IsCurve k F] (h : Leading O n x) (hn : 0 < n)
    {P : Place k F} (ne : P ≠ O) {c : k} (e : P.res x = c) :
    0 < P.ord (x - algebraMap k F c) :=
  (P.van_iff (h.shift c hn).ne).mp ((P.res_eq_iff (h.reg ne)).mp e)

/-- A zero of order at least the degree accounts for all the poles of the reciprocal. -/
lemma exhaust [DivisorTheory.{u, v} k] [IsCurve k F] (h : Leading O n x) (hn : 0 < n)
    {P : Place k F} (hp : n ≤ P.ord x) : Leading P n x⁻¹ :=
  of_degree (by rw [P.ord_inv]; exact neg_le_neg hp) (by rw [fdeg_inv, h.degree]) hn

/-- A pole of a function in the filtration must be the chosen place. -/
lemma unique_pole (h : Leading O n x) {P : Place k F} (hp : P.ord x < 0) : P = O :=
  of_not_not fun ne => hp.not_ge (h.reg ne)

/-- A function with a single simple pole separates all finite places by its residues. -/
lemma injective_one [DivisorTheory.{u, v} k] [IsCurve k F] (h : Leading O 1 x)
    {P Q : Place k F} (p : P ≠ O) (q : Q ≠ O) (e : P.res x = Q.res x) : P = Q := by
  have t := h.shift (Q.res x) (by decide)
  have lp := h.pos_of_res (by decide) p e
  have lq := h.pos_of_res (by decide) q rfl
  exact (t.exhaust (by decide) (P := Q) (by omega)).unique_pole (by simpa)

end Leading
end AbcDConjecture.Vojta.Unbounded.Four.LowGenus
