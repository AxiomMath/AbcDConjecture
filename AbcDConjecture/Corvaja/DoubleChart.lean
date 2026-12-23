/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Corvaja.Branches
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Algebraic.Defs
import AbcDConjecture.Corvaja.ChartOrders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Fiber
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.RiemannSpace
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.WeakRiemannRoch
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Classification
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.CubicEquation
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.PoleFiltration
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.SourceFields
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Single
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Double-cover coordinates on a field of genus zero or one -/

namespace AbcDConjecture.Corvaja

open Vojta.Unbounded.Four Vojta.Unbounded.Four.LowGenus
open Finsupp (single)
open IntermediateField

universe u v

section PoleOrders

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F] {O : Place k F}

-- A rational function in a parameter of order -2 can only have even order.
private theorem not_mem_of_odd_order {t s : F} (ht : O.ord t = -2)
    (hs : ¬ Even (O.ord s)) : s ∉ k⟮t⟯ := by
  intro hmem
  have hs0 : s ≠ 0 := fun h ↦ hs (by simp [h, O.ord_zero])
  obtain ⟨m, hm⟩ := parameter_order_dvd O (show O.ord t < 0 by omega) hs0 hmem
  exact hs ⟨-m, by rw [ht] at hm; omega⟩

variable [IsCurve k F]

private theorem leading_iff_jump [DivisorTheory.{u, v} k] (n : ℕ) :
    (∃ x, Leading O (n + 1) x) ↔
      ell (single O (n : ℤ)) < ell (single O (↑(n + 1 : ℕ) : ℤ)) := by
  have he : single O (n : ℤ) = single O (↑(n + 1 : ℕ) : ℤ) - single O 1 := by
    rw [Nat.cast_add, Nat.cast_one, Finsupp.single_add, add_sub_cancel_right]
  rw [he, ell_jump_iff, Finsupp.single_eq_same]
  exact exists_congr fun x => ⟨fun h => ⟨below_iff.mp h.toBelow, h.ne, h.ord⟩,
    fun ⟨h, hne, hord⟩ => ⟨below_iff.mpr h, hne, hord⟩⟩

-- Once the simple-pole step has no jump, its deficiency is already the genus.
private theorem leading_of_genus_one [RiemannRochBounds.{u, v} k]
    (hg : genus k F = 1) (hno : ¬ ∃ x, Leading O 1 x) (n : ℕ) (hn : 0 < n) :
    ∃ x, Leading O (n + 1) x := by
  have hfirst := (leading_iff_jump (O := O) 0).not.mp (by simpa using hno)
  have hone : ell (single O 1) ≤ 1 := by simpa using hfirst
  have hmono := deficiency_mono (show single O 1 ≤ single O (n : ℤ) from
    (single_le_divisor (Finsupp.single_nonneg.mpr (Int.natCast_nonneg _))).mpr
      (by rw [Finsupp.single_eq_same]; omega))
  have hlower := rr_lower (single O (↑(n + 1 : ℕ) : ℤ))
  simp only [deg_single, hg] at hmono hlower
  rw [leading_iff_jump]
  omega

end PoleOrders

attribute [local instance] FunctionField.divisorTheory FunctionField.weakRR

/-- A single form of quadratic presentation works for both low genera. -/
public theorem double_chart
    {k F : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [IsCurve k F]
    {g : ℕ} (hg : genus k F = g) (hg1 : g ≤ 1) :
    ∃ (a b : k) (t s : F), (g = 0 ∨ g = 1 ∧ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) ∧
      s ^ 2 = Polynomial.aeval t (branchPolynomial g a b) ∧ Transcendental k t ∧
      s ∉ k⟮t⟯ ∧ k⟮t, s⟯ = ⊤ := by
  obtain ⟨O⟩ := nonempty_place (k := k) F
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
  · obtain ⟨s, hs⟩ := exists_line hg O
    have ht : Leading O 2 (s ^ 2) := hs.pow 2
    refine ⟨0, 0, s ^ 2, s, Or.inl rfl, by simp [branchPolynomial],
      (ht.nonconstant (by decide)).transcendental, not_mem_of_odd_order ht.ord ?_, ?_⟩
    · rw [hs.ord]
      rintro ⟨z, hz⟩
      omega
    · have hgen := finrank_eq_one_iff_eq_top.mp (hs.rank (by decide))
      apply top_unique
      rw [← hgen, adjoin_simple_le_iff]
      exact mem_adjoin_pair_right _ _ _
  · have hno : ¬ ∃ x, Leading O 1 x := by
      rintro ⟨x, hx⟩
      have := hx.genus_zero
      omega
    have hconst (x : F) (hx : Below O 1 x) : ∃ c, x = algebraMap k F c := by
      obtain ⟨c, hc⟩ := constant_of_reg (hx.drop (fun h => hno ⟨x, h⟩)).reg_all
      exact ⟨c, hc.symm⟩
    obtain ⟨t, s, a, b, ht, hs, he, hdisc⟩ := exists_equation hconst
      (leading_of_genus_one hg hno 1 (by decide)) (leading_of_genus_one hg hno 2 (by decide))
    refine ⟨a, b, t, s, Or.inr ⟨rfl, hdisc⟩, by simpa [branchPolynomial] using he,
      (ht.nonconstant (by decide)).transcendental, not_mem_of_odd_order ht.ord ?_, ?_⟩
    · rw [hs.ord]
      rintro ⟨z, hz⟩
      omega
    · apply generates_of_coprime
      rw [ht.rank (by decide), hs.rank (by decide)]
      decide

end AbcDConjecture.Corvaja
