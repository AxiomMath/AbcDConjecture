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
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import AbcDConjecture.Vojta.Unbounded.Four.MarkCount
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Finsupp.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting distinct marks of a mixed-power tuple -/

namespace AbcDConjecture.Corvaja

open Vojta.Unbounded.Four

attribute [local instance] FunctionField.divisorTheory

/-- On a mixed-degree surface, the poles of the third coordinate cost no extra marks. -/
public theorem power_marks
    {k F : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [IsCurve k F]
    {a c : ℕ} (ha : 0 < a) (hc : 0 < c) {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (he : x ^ a + y ^ a + z ^ c = 1) :
    let f : Fin 4 → F := ![1, -(x ^ a), -(y ^ a), -(z ^ c)]
    let H := deg (lineDiv k f)
    ((marks k f).ncard : ℝ) ≤ (4 / (a : ℝ) + 1 / (c : ℝ)) * H ∧
      (Nonconstant k x ∨ Nonconstant k y ∨ Nonconstant k z → 0 < H) := by
  classical
  let f : Fin 4 → F := ![1, -(x ^ a), -(y ^ a), -(z ^ c)]
  let H := deg (lineDiv k f)
  change ((marks k f).ncard : ℝ) ≤ (4 / (a : ℝ) + 1 / (c : ℝ)) * H ∧ _
  have hline : 0 ≤ lineDiv k f := by
    simpa [f] using neg_divs_le_lineDiv (k := k) f (0 : Fin 4)
  have hpower (t : F) (n : ℕ) (i : Fin 4) (hi : f i = -(t ^ n)) :
      (n : ℤ) * (fdeg (k := k) t : ℤ) ≤ H := by
    have hp : poles (k := k) (-(t ^ n)) ≤ lineDiv k f := by
      rw [poles_le_iff hline, ← hi]
      exact neg_divs_le_lineDiv f i
    have hd := deg_mono hp
    rw [poles_neg, poles_pow, map_nsmul, nsmul_eq_mul, deg_poles] at hd
    exact hd
  have hdx := hpower x a 1 rfl
  have hdy := hpower y a 2 rfl
  have hdz := hpower z c 3 rfl
  let D : Divisor k F := poles x + poles x⁻¹ + poles y + poles y⁻¹ + poles z⁻¹
  have hD : 0 ≤ D := by
    dsimp [D]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (poles_nonneg _) (poles_nonneg _))
      (poles_nonneg _)) (poles_nonneg _)) (poles_nonneg _)
  have hsub : marks k f ⊆ (D.support : Set (Place k F)) := by
    intro P hP
    by_contra hnot
    have hzero : D P = 0 := by
      simpa only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] using hnot
    simp only [D, Finsupp.add_apply] at hzero
    have hregs : P.Reg x ∧ P.Reg x⁻¹ ∧ P.Reg y ∧ P.Reg y⁻¹ ∧ P.Reg z⁻¹ := by
      simp only [← poles_apply_eq_zero]
      have hnonneg (t : F) : 0 ≤ poles (k := k) t P := poles_nonneg t P
      have := hnonneg x
      have := hnonneg x⁻¹
      have := hnonneg y
      have := hnonneg y⁻¹
      have := hnonneg z⁻¹
      omega
    obtain ⟨hrx, hrix, hry, hriy, hriz⟩ := hregs
    have order_zero {t : F} (ht : t ≠ 0) (hreg : P.Reg t) (hinv : P.Reg t⁻¹) :
        P.ord t = 0 := by
      have hprod := P.ord_mul ht (inv_ne_zero ht)
      rw [mul_inv_cancel₀ ht, P.ord_one] at hprod
      change 0 ≤ P.ord t at hreg
      change 0 ≤ P.ord t⁻¹ at hinv
      omega
    have hox := order_zero hx hrx hrix
    have hoy := order_zero hy hry hriy
    have hzeq : z ^ c = 1 - (x ^ a + y ^ a) :=
      eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact he)
    have hrz : P.Reg z := by
      have hpow : P.Reg (z ^ c) := by
        rw [hzeq]
        exact P.reg_sub P.reg_one (P.reg_add
          (by simp [Place.Reg, P.ord_pow, hox]) (by simp [Place.Reg, P.ord_pow, hoy]))
      rw [Place.Reg, P.ord_pow] at hpow
      exact nonneg_of_mul_nonneg_right hpow (by exact_mod_cast hc)
    have hoz := order_zero hz hrz hriz
    have ho (i : Fin 4) : P.ord (f i) = 0 := by
      fin_cases i <;> simp [f, P.ord_pow, hox, hoy, hoz]
    obtain ⟨i, j, hij⟩ := hP
    exact hij ((ho i).trans (ho j).symm)
  have hmarks : ((marks k f).ncard : ℤ) ≤ deg D := by
    have hn := Set.ncard_le_ncard hsub D.support.finite_toSet
    rw [Set.ncard_coe_finset] at hn
    exact (Int.ofNat_le.mpr hn).trans (support_card_le_deg hD)
  constructor
  · have hfrac (t : F) (n : ℕ) (hn : 0 < n) (hb : (n : ℤ) * (fdeg (k := k) t : ℤ) ≤ H) :
        (fdeg (k := k) t : ℝ) ≤ (H : ℝ) / n := by
      apply (le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).2
      rw [mul_comm]
      exact_mod_cast hb
    have hsum : ((marks k f).ncard : ℤ) ≤
        2 * (fdeg (k := k) x : ℤ) + 2 * (fdeg (k := k) y : ℤ) + fdeg (k := k) z := by
      simp only [D, map_add, deg_poles, fdeg_inv] at hmarks
      omega
    calc
      _ ≤ 2 * (fdeg (k := k) x : ℝ) + 2 * (fdeg (k := k) y : ℝ) + fdeg (k := k) z := by
        exact_mod_cast hsum
      _ ≤ 2 * ((H : ℝ) / a) + 2 * ((H : ℝ) / a) + (H : ℝ) / c := by
        linarith only [hfrac x a ha hdx, hfrac y a ha hdy, hfrac z c hc hdz]
      _ = _ := by simp only [div_eq_mul_inv]; ring
  · have hpos (t : F) (n : ℕ) (hn : 0 < n) (ht : Nonconstant k t)
        (hb : (n : ℤ) * (fdeg (k := k) t : ℤ) ≤ H) : 0 < H :=
      (mul_pos (by exact_mod_cast hn) (by exact_mod_cast ht.fdeg_pos)).trans_le hb
    rintro (ht | ht | ht)
    · exact hpos x a ha ht hdx
    · exact hpos y a ha ht hdy
    · exact hpos z c hc ht hdz

end AbcDConjecture.Corvaja
