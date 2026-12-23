/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.ClassificationStatement
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.FirstOrderTest
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.PoleFiltration
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.RiemannSpace
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.CubicChart
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.CubicEquation
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Finsupp.Order

/-!
# Classification in genus zero and one

Weak Riemann–Roch relates the jumps of the pole filtration at a place to the genus.
In genus zero, it supplies a function with a single simple pole. In genus one, the
jumps at orders two and three supply the functions used to construct a cubic chart.
-/

namespace AbcDConjecture.Vojta.Unbounded.Four.LowGenus

open AbcDConjecture.Transcendence (qbar)
open Finsupp (single)

universe u v

section PoleOrders

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  [RiemannRochBounds.{u, v} k] [IsCurve k F] {O : Place k F}

private theorem lead_iff (n : ℕ) :
    (∃ x, Leading O (n + 1) x) ↔
      ell (single O (n : ℤ)) < ell (single O (↑(n + 1 : ℕ) : ℤ)) := by
  have eq : single O (n : ℤ) = single O (↑(n + 1 : ℕ) : ℤ) - single O 1 := by
    rw [Nat.cast_add, Nat.cast_one, Finsupp.single_add, add_sub_cancel_right]
  rw [eq, ell_jump_iff, Finsupp.single_eq_same]
  exact exists_congr fun x => ⟨fun h => ⟨below_iff.mp h.toBelow, h.ne, h.ord⟩,
    fun ⟨b, ne, ord⟩ => ⟨below_iff.mpr b, ne, ord⟩⟩

private theorem genus_le (g : ℕ) (h : ∀ n ≥ g, ∃ x, Leading O (n + 1) x) :
    genus k F ≤ g := by
  have low (n : ℕ) (hn : g ≤ n) : n + 1 ≤ ell (single O (n : ℤ)) + g := by
    induction n, hn using Nat.le_induction with
    | base =>
      have pos : 0 < ell (single O (g : ℤ)) :=
        ell_pos_iff.mpr ⟨1, one_mem_space.mpr
          (Finsupp.single_nonneg.mpr (Int.natCast_nonneg _)), one_ne_zero⟩
      omega
    | succ n hn ih =>
      have := (lead_iff n).mp (h n hn)
      omega
  obtain ⟨m, hm⟩ := rr_high (k := k) F
  specialize hm (single O (↑(g + m.toNat) : ℤ)) (by rw [deg_single]; omega)
  rw [deg_single] at hm
  have := low (g + m.toNat) (Nat.le_add_right ..)
  omega

/-- A function with just one simple pole forces the curve to have genus zero. -/
public theorem Leading.genus_zero {x : F} (h : Leading O 1 x) : genus k F = 0 := by
  refine Nat.eq_zero_of_le_zero (genus_le (O := O) 0 ?_)
  exact fun n _ => ⟨x ^ (n + 1), by simpa using h.pow (n + 1)⟩

/-- At each place of a genus-zero curve there is a function with just a simple pole there. -/
public theorem exists_line (hg : genus k F = 0) (O : Place k F) : ∃ x, Leading O 1 x := by
  rw [lead_iff]
  have := ell_genus_zero (D := single O 1) hg (by simp)
  simp at this ⊢
  omega

private theorem no_simple_of_genus_one (hg : genus k F = 1) : ¬ ∃ x, Leading O 1 x := by
  rintro ⟨x, hx⟩
  have := hx.genus_zero
  omega

private theorem lead_of_genus_one (hg : genus k F = 1) (n : ℕ) (hn : 0 < n) :
    ∃ x, Leading O (n + 1) x := by
  have one : ell (single O 1) ≤ 1 := by
    have := no_simple_of_genus_one (O := O) hg
    rw [lead_iff] at this
    simpa using this
  have up := deficiency_mono (show single O 1 ≤ single O (n : ℤ) from
    (single_le_divisor (Finsupp.single_nonneg.mpr (Int.natCast_nonneg _))).mpr
      (by rw [Finsupp.single_eq_same]; omega))
  have lo := rr_lower (single O (↑(n + 1 : ℕ) : ℤ))
  simp only [deg_single] at up lo
  rw [lead_iff]
  omega

end PoleOrders

section Cubic

variable {F : Type v} [Field F] [Algebra qbar F] [IsCurve qbar F] {O : Place qbar F}

/-- The cubic monomial of each valid pole order has exactly that pole order at the origin. -/
public theorem CubicChart.leading_term [FinitenessOfSupport.{0, v} qbar]
    (s : CubicChart O) {n : ℕ} (hn : n ≠ 1) : Leading O n (term 1 n s.x s.y) := by
  rw [term, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
  split
  · simpa only [show n / 2 * 2 = n by omega] using s.leading_x.pow (n / 2)
  · simpa only [show (n - 3) / 2 * 2 + 3 = n by omega] using
      (s.leading_x.pow ((n - 3) / 2)).mul s.leading_y

variable [RiemannRochBounds.{0, v} qbar]

/-- A nonsingular cubic chart with a double and triple pole has genus one. -/
public theorem CubicChart.genus_one (s : CubicChart O) : genus qbar F = 1 := by
  have le : genus qbar F ≤ 1 := genus_le (O := O) 1 fun n hn => ⟨_, s.leading_term (by omega)⟩
  by_contra ne
  obtain ⟨x, hx⟩ := exists_line (by omega) O
  exact s.no_simple hx

/-- Construct a short Weierstrass chart at a chosen place of a genus-one curve. -/
public theorem exists_chart (hg : genus qbar F = 1) (O : Place qbar F) :
    Nonempty (CubicChart O) := by
  have h1 : ∀ t, Below O 1 t → ∃ c, t = algebraMap qbar F c := by
    intro t ht
    have drop := ht.drop (fun e => no_simple_of_genus_one hg ⟨t, e⟩)
    obtain ⟨c, rfl⟩ := constant_of_reg drop.reg_all
    exact ⟨c, rfl⟩
  obtain ⟨x, y, a, b, hx, hy, eq, sm⟩ := exists_equation h1
    (lead_of_genus_one hg 1 (by decide)) (lead_of_genus_one hg 2 (by decide))
  exact ⟨⟨a, b, sm, x, y, eq, hx.poles_eq, hy.poles_eq⟩⟩

end Cubic

/-- Low-genus classification over the algebraic closure of the rationals. -/
public theorem classification [hu : RiemannRochBounds.{0, u} qbar]
    [RiemannRochBounds.{0, v} qbar] : Classification.{u, v} where
  line h O := by
    let := hu
    obtain ⟨x, hx⟩ := exists_line (k := qbar) h O
    exact ⟨x, hx.poles_eq⟩
  cubic h O := by
    obtain ⟨s⟩ := exists_chart h O
    exact ⟨s.upgrade⟩

end AbcDConjecture.Vojta.Unbounded.Four.LowGenus
