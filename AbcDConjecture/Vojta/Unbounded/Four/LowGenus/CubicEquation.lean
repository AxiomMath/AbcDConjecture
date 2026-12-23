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
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.PoleFiltration
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Constructing a short Weierstrass equation

Starting with functions having a double and a triple pole at the chosen place and no
other poles, successive changes of coordinates cancel the high poles in `y² - x³`.
If the resulting cubic were singular, it would give a function with a single simple pole,
contrary to the hypothesis on the first filtration step.
-/

namespace AbcDConjecture.Vojta.Unbounded.Four.LowGenus

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  {O : Place k F} {x y : F}

section Cancellation

variable [PlaceTheory.{u, v} k] [IsCurve k F]

private theorem reduce6 [IsAlgClosed k] (hx : Leading O 2 x) (hy : Leading O 3 y) :
    ∃ x', Leading O 2 x' ∧ Below O 5 (y ^ 2 - x' ^ 3) := by
  obtain ⟨c, hc, h⟩ := Leading.cancel (n := 5) (hy.pow 2) (hx.pow 3)
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < 3 by decide)
  refine ⟨algebraMap k F t * x, hx.cmul (fun e => hc (by simp [e])), ?_⟩
  rwa [mul_pow, ← map_pow]

variable [CharZero k]

private theorem reduce5 (hx : Leading O 2 x) (hy : Leading O 3 y)
    (h : Below O 5 (y ^ 2 - x ^ 3)) :
    ∃ y', Leading O 3 y' ∧ Below O 4 (y' ^ 2 - x ^ 3) := by
  obtain ⟨c, hc⟩ := h.cancel (hx.mul hy)
  obtain ⟨t, rfl⟩ : ∃ t, c = 2 * t := ⟨c / 2, by field_simp⟩
  refine ⟨y - algebraMap k F t * x, hy.sub (hx.toBelow.cmul t) (by decide), ?_⟩
  rw [show (y - algebraMap k F t * x) ^ 2 - x ^ 3 =
    (y ^ 2 - x ^ 3 - algebraMap k F (2 * t) * (x * y)) +
      algebraMap k F (t ^ 2) * x ^ 2 by simp [map_ofNat]; ring]
  exact hc.add ((hx.pow 2).toBelow.cmul _)

private theorem reduce4 (hx : Leading O 2 x) (h : Below O 4 (y ^ 2 - x ^ 3)) :
    ∃ x', Leading O 2 x' ∧ Below O 3 (y ^ 2 - x' ^ 3) := by
  obtain ⟨c, hc⟩ := h.cancel (hx.pow 2)
  obtain ⟨t, rfl⟩ : ∃ t, c = -3 * t := ⟨-(c / 3), by field_simp⟩
  refine ⟨x - algebraMap k F t, hx.shift t (by decide), ?_⟩
  rw [show y ^ 2 - (x - algebraMap k F t) ^ 3 =
    (y ^ 2 - x ^ 3 - algebraMap k F (-3 * t) * x ^ 2) -
      algebraMap k F (3 * t ^ 2) * x + algebraMap k F (t ^ 3) by simp [map_ofNat]; ring]
  exact (hc.sub ((hx.toBelow.cmul _).mono (by decide))).add (.const _)

private theorem reduce3 (hy : Leading O 3 y) (h : Below O 3 (y ^ 2 - x ^ 3)) :
    ∃ y', Leading O 3 y' ∧ Below O 2 (y' ^ 2 - x ^ 3) := by
  obtain ⟨c, hc⟩ := h.cancel hy
  obtain ⟨t, rfl⟩ : ∃ t, c = 2 * t := ⟨c / 2, by field_simp⟩
  refine ⟨y - algebraMap k F t, hy.shift t (by decide), ?_⟩
  rw [show (y - algebraMap k F t) ^ 2 - x ^ 3 =
    (y ^ 2 - x ^ 3 - algebraMap k F (2 * t) * y) +
      algebraMap k F (t ^ 2) by simp [map_ofNat]; ring]
  exact hc.add (.const _)

end Cancellation

private theorem simple_of_sq {t : F} (h : Leading O 2 (t ^ 2)) : Leading O 1 t := by
  refine .of_pos ?_ ?_ (by decide)
  · have o := h.ord
    rw [O.ord_pow] at o
    change (2 : ℤ) * O.ord t = -2 at o
    omega
  · intro P ne
    have o := h.reg ne
    rw [Place.Reg, P.ord_pow] at o
    change 0 ≤ (2 : ℤ) * P.ord t at o
    change 0 ≤ P.ord t
    omega

variable [IsAlgClosed k] [CharZero k]

private theorem of_singular {a b : k} (h : 4 * a ^ 3 + 27 * b ^ 2 = 0) :
    ∃ r, a = -3 * r ^ 2 ∧ b = 2 * r ^ 3 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-a / 3) (show 0 < 2 by decide)
  obtain rfl : a = -3 * r ^ 2 := by rw [hr]; field_simp
  have e : b ^ 2 = (2 * r ^ 3) ^ 2 := by linear_combination h / 27
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with eq | eq
  · exact ⟨r, rfl, eq⟩
  · exact ⟨-r, by ring, by rw [eq]; ring⟩

private theorem smooth (hx : Leading O 2 x) {a b : k}
    (e : y ^ 2 = x ^ 3 + algebraMap k F a * x + algebraMap k F b)
    (h1 : ∀ t, Below O 1 t → ∃ c, t = algebraMap k F c) : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  intro h
  obtain ⟨r, rfl, rfl⟩ := of_singular h
  let t := y / (x - algebraMap k F r)
  have eq : t ^ 2 = x - algebraMap k F (-2 * r) := by
    dsimp only [t]
    rw [div_pow, e]
    apply (div_eq_iff (pow_ne_zero _ (hx.shift r (by decide)).ne)).mpr
    simp [map_ofNat]
    ring
  have ht : Leading O 1 t := simple_of_sq (by rw [eq]; exact hx.shift _ (by decide))
  obtain ⟨c, hc⟩ := h1 t ht.toBelow
  exact ht.nonconstant (by decide) ⟨c, hc.symm⟩

/-- If all functions with pole bound `O` are constant, functions of exact pole orders
`2` and `3` give short Weierstrass coordinates with nonzero discriminant. -/
public theorem exists_equation [PlaceTheory.{u, v} k] [IsCurve k F]
    (h1 : ∀ t, Below O 1 t → ∃ c, t = algebraMap k F c)
    (h2 : ∃ x, Leading O 2 x) (h3 : ∃ y, Leading O 3 y) :
    ∃ x y a b, Leading O 2 x ∧ Leading O 3 y ∧
      y ^ 2 = x ^ 3 + algebraMap k F a * x + algebraMap k F b ∧ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  obtain ⟨x, hx⟩ := h2
  obtain ⟨y, hy⟩ := h3
  obtain ⟨x, hx, h⟩ := reduce6 hx hy
  obtain ⟨y, hy, h⟩ := reduce5 hx hy h
  obtain ⟨x, hx, h⟩ := reduce4 hx h
  obtain ⟨y, hy, h⟩ := reduce3 hy h
  obtain ⟨a, ha⟩ := h.cancel hx
  obtain ⟨b, hb⟩ := h1 _ ha
  have e : y ^ 2 = x ^ 3 + algebraMap k F a * x + algebraMap k F b := by rw [← hb]; ring
  exact ⟨x, y, a, b, hx, hy, e, smooth hx e h1⟩

end AbcDConjecture.Vojta.Unbounded.Four.LowGenus
