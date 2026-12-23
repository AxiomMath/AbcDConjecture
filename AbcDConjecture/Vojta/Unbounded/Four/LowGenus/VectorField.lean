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
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Jets
public import Mathlib.RingTheory.Derivation.Basic
import AbcDConjecture.Transcendence.Shared.FieldDerivation
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Classification
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.ClassificationStatement
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.CubicChart
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.FirstOrderTest
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.PoleFiltration
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.RegularDerivation
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.LinearCombination

/-!
# A nowhere-vanishing vector field on the cubic

The derivation defined by `δ x = 2y` and `δ y = 3x² + a` increases the pole bound at the
origin by at most one. Thus it is regular at every place. Smoothness gives nonvanishing
at the finite places, and the order drop from `x` to `δ x` gives it at the origin.
-/

namespace AbcDConjecture.Vojta.Unbounded.Four.LowGenus

open AbcDConjecture.Transcendence (qbar)

universe v

section DerivativeBounds

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private def Bound (O : Place k F) (δ : Derivation k F F) (n : ℕ) (f : F) : Prop :=
  Below O n f ∧ Below O (n + 1) (δ f)

variable {O : Place k F} {δ : Derivation k F F}

private theorem Bound.mul {n m : ℕ} {f g : F}
    (hf : Bound O δ n f) (hg : Bound O δ m g) : Bound O δ (n + m) (f * g) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul]
  exact (hf.1.mul hg.2).add ((hg.1.mul hf.2).mono (by omega))

private theorem Bound.pow {n : ℕ} {f : F} (hf : Bound O δ n f) (d : ℕ) :
    Bound O δ (d * n) (f ^ d) := by
  induction d with
  | zero =>
    rw [zero_mul, pow_zero]
    exact ⟨Leading.one.toBelow, by rw [δ.map_one_eq_zero]; exact .zero⟩
  | succ d ih => rw [Nat.succ_mul, pow_succ]; exact ih.mul hf

private theorem bound_term {x y : F} (hx : Bound O δ 2 x) (hy : Bound O δ 3 y)
    (j : ℕ) (v : Valid 1 j) : Bound O δ j (term 1 j x y) := by
  have := v.resolve_left (by decide)
  rw [term, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
  split
  · simpa only [show j / 2 * 2 = j by omega] using hx.pow (j / 2)
  · simpa only [show (j - 3) / 2 * 2 + 3 = j by omega] using (hx.pow ((j - 3) / 2)).mul hy

end DerivativeBounds

variable {F : Type v} [Field F] [Algebra qbar F] [IsCurve qbar F]
  {O : Place qbar F} {δ : Derivation qbar F F}

private theorem filtered [DivisorTheory.{0, v} qbar] (s : CubicChart O)
    (hx : Bound O δ 2 s.x) (hy : Bound O δ 3 s.y) (n : ℕ) {f : F}
    (hf : Below O n f) : Below O (n + 1) (δ f) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨c, rfl⟩ := constant_of_reg hf.reg_all
    rw [δ.map_algebraMap]
    exact .zero
  | succ n ih =>
    by_cases hn : n + 1 = 1
    · have h' := hf.drop (fun h => s.no_simple (hn ▸ h))
      exact (ih h').mono (Nat.le_succ _)
    · let g := term 1 (n + 1) s.x s.y
      have hg : Leading O (n + 1) g := s.leading_term hn
      obtain ⟨c, hc⟩ := hf.cancel hg
      have hd := ((bound_term hx hy (n + 1) (.inr hn)).2.cmul c)
      have eq : δ f = δ (f - algebraMap qbar F c * g) + algebraMap qbar F c * δ g := by
        rw [map_sub, δ.leibniz, smul_eq_mul, smul_eq_mul, δ.map_algebraMap, mul_zero, add_zero,
          sub_add_cancel]
      rw [eq]
      exact ((ih hc).mono (Nat.le_succ _)).add hd

variable [RiemannRochBounds.{0, v} qbar]

private theorem live (s : CubicChart O) (dx : δ s.x = algebraMap qbar F 2 * s.y)
    (dy : δ s.y = algebraMap qbar F 3 * s.x ^ 2 + algebraMap qbar F s.a) (P : Place qbar F) :
    Live δ P := by
  have lead : Leading O 3 (δ s.x) := by rw [dx]; exact s.leading_y.cmul (by norm_num)
  have bx : Bound O δ 2 s.x := ⟨s.leading_x.toBelow, lead.toBelow⟩
  have by' : Bound O δ 3 s.y := ⟨s.leading_y.toBelow, by
    rw [dy]; exact ((s.leading_x.pow 2).toBelow.cmul 3).add (.const _)⟩
  have reg {z} (hz : P.Reg z) := regular_of_filtered (fun {n _} => filtered s bx by' n) hz
  by_cases p : P = O
  · subst P
    exact ⟨reg, s.x, lead.ne, by rw [lead.ord, s.leading_x.ord]; decide⟩
  have rx := s.leading_x.reg p
  have ry := s.leading_y.reg p
  by_cases y : P.res s.y = 0
  · apply Live.of_unit reg ry
    have r3 := P.reg_algebraMap 3
    have r2 := P.reg_pow rx 2
    rw [dy, P.res_add (P.reg_mul r3 r2) (P.reg_algebraMap _), P.res_mul r3 r2,
      P.res_pow, P.res_algebraMap, P.res_algebraMap]
    exact s.simple_root p y
  · apply Live.of_unit reg rx
    rw [dx, P.res_mul (P.reg_algebraMap _) ry, P.res_algebraMap]
    exact mul_ne_zero (by norm_num) y

/-- In genus one there is a vector field regular and nonvanishing at every place. -/
public theorem exists_velocity (hg : genus qbar F = 1) :
    ∃ δ : Derivation qbar F F, ∀ P, Live δ P := by
  obtain ⟨O⟩ := nonempty_place (k := qbar) F
  obtain ⟨s⟩ := exists_chart hg O
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap qbar F).injective
  have ai : AlgebraicIndependent qbar (fun _ : Unit => s.x) :=
    algebraicIndependent_unique_type_iff.mpr (s.leading_x.nonconstant (by decide)).transcendental
  obtain ⟨δ, hδ⟩ := AbcDConjecture.Transcendence.FieldDerivation.derivation_of_independent
    ai (fun _ => algebraMap qbar F 2 * s.y)
  have dx : δ s.x = algebraMap qbar F 2 * s.y := hδ ()
  refine ⟨δ, live s dx ?_⟩
  have eq := congrArg δ s.equation
  rw [δ.leibniz_pow, map_add, map_add, δ.leibniz_pow, δ.leibniz, dx,
    δ.map_algebraMap, δ.map_algebraMap] at eq
  simp only [smul_eq_mul, nsmul_eq_mul, map_ofNat, Nat.cast_ofNat] at eq
  rw [map_ofNat]
  apply mul_left_cancel₀ (mul_ne_zero (show (2 : F) ≠ 0 by norm_num) s.leading_y.ne)
  linear_combination eq

end AbcDConjecture.Vojta.Unbounded.Four.LowGenus
