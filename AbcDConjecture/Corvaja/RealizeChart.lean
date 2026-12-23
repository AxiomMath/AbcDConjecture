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
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Algebraic.Defs
import AbcDConjecture.Corvaja.ChartOrders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Fiber
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.WeakRiemannRoch
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.FirstOrderTest
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.PoleFiltration
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.SourceModels
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Realizing the specialized branch polynomial in a field of the right genus -/

namespace AbcDConjecture.Corvaja

open Vojta.Unbounded.Four
open Transcendence (qbar)
open scoped IntermediateField

/-- At a pole of order two of `t`, every nonzero rational function of `t` has even order. -/
private theorem chart_parameters {F : Type} [Field F] [Algebra qbar F]
    (O : Place qbar F) {t s : F} (ht : O.ord t = -2) (hs : O.ord s % 2 = 1) :
    Transcendental qbar t ∧ s ∉ qbar⟮t⟯ := by
  have hneg : O.ord t < 0 := by omega
  refine ⟨(O.nonconstant_of_ord_ne hneg.ne).transcendental, ?_⟩
  intro hm
  obtain ⟨m, hm⟩ := parameter_order_dvd O hneg (O.ne_zero_of_ord_ne (by omega)) hm
  rw [ht] at hm
  omega

/-- The cubic identity follows from its residue identity at infinitely many places. -/
private theorem model_cubic_eq {F : Type} [Field F] [Algebra qbar F] [IsCurve qbar F]
    [FinitenessOfSupport.{0, 0} qbar] {O : Place qbar F} {a b : qbar}
    (M : LowGenus.Model O 1 a b) :
    M.y ^ 2 = Polynomial.aeval M.x (branchPolynomial 1 a b) := by
  by_contra he
  let p := branchPolynomial 1 a b
  let z := M.y ^ 2 - Polynomial.aeval M.x p
  have hz : z ≠ 0 := sub_ne_zero.mpr he
  have hfin := FinitenessOfSupport.finite (k := qbar) z
  have hsurj : Set.SurjOn (fun P : Place qbar F => P.res M.x)
      {P | P.ord z ≠ 0} Set.univ := by
    intro c _
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 3 + a * c + b) (n := 2) (by decide)
    obtain ⟨P, hP, hc, _⟩ := M.lift (u := c) (v := d) (by simpa using hd)
    refine ⟨P, ?_, hc⟩
    have hy := P.reg_pow (M.reg_y hP) 2
    have hp := P.reg_aeval (M.reg_x hP) p
    have hres : P.res z = 0 := by
      change P.res (M.y ^ 2 - Polynomial.aeval M.x p) = 0
      rw [P.res_sub hy hp, P.res_pow, P.res_aeval (M.reg_x hP), sub_eq_zero]
      simpa [p, branchPolynomial] using M.eqn hP
    have hvan := (P.res_eq_zero_iff (P.reg_sub hy hp)).mp hres
    exact ((P.van_iff hz).mp hvan).ne'
  exact (Set.infinite_univ_iff.mpr (inferInstance : Infinite qbar)).not_finite
    (hfin.of_surjOn _ hsurj)

/-- Every admissible low-genus branch polynomial has its prescribed geometric realization. -/
public theorem realize_chart
    {g : ℕ} {a b : qbar} (h : g = 0 ∨ g = 1 ∧ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra qbar F) (_ : IsCurve qbar F) (t s : F),
      genus qbar F = g ∧ s ^ 2 = Polynomial.aeval t (branchPolynomial g a b) ∧
      Transcendental qbar t ∧ s ∉ qbar⟮t⟯ := by
  have : DivisorTheory.{0, 0} qbar := FunctionField.divisorTheory
  have : RiemannRochBounds.{0, 0} qbar := FunctionField.weakRR
  obtain ⟨F, instF, instAlg, instCurve, O, ⟨M⟩⟩ := LowGenus.Source.realize h
  rcases h with rfl | ⟨rfl, _⟩
  · have hx : LowGenus.Leading O 1 M.x := by
      simpa [LowGenus.term] using M.leading 1 (.inl rfl)
    have hs : O.ord M.x = -1 := by simpa using hx.ord
    refine ⟨F, instF, instAlg, instCurve, M.x ^ 2, M.x, M.genus_eq,
      by simp [branchPolynomial], ?_⟩
    exact chart_parameters O (by rw [O.ord_pow, hs]; decide) (by omega)
  · have hx : LowGenus.Leading O 2 M.x := by
      simpa [LowGenus.term] using M.leading 2 (.inr (by decide))
    have hy : LowGenus.Leading O 3 M.y := by
      simpa [LowGenus.term] using M.leading 3 (.inr (by decide))
    exact ⟨F, instF, instAlg, instCurve, M.x, M.y, M.genus_eq, model_cubic_eq M,
      chart_parameters O (by simpa using hx.ord) (by rw [hy.ord]; decide)⟩

end AbcDConjecture.Corvaja
