/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
import AbcDConjecture.Vojta.Unbounded.FieldTerms
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.HeightMachine
import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorTheory
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Classification
import AbcDConjecture.Vojta.Unbounded.Four.MinimalException
import AbcDConjecture.Vojta.Unbounded.Four.MinimalExceptionStatement
import AbcDConjecture.Vojta.Unbounded.Four.Necessity.ExcessStatement
import AbcDConjecture.Vojta.Unbounded.Four.Necessity.ForcedCurves
import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.FinCases

/-! # A uniform exceptional polynomial tested on arbitrary source curves -/

namespace AbcDConjecture.Corvaja

open Filter Vojta.Unbounded Vojta.Unbounded.Four
open Transcendence (qbar)

/-- The exceptional polynomial also kills parametrizations whose coordinates need not generate
  their ambient low-genus function field. -/
public theorem forced_equation {b : ℝ} (hb : 1 < b) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra qbar F] [IsCurve qbar F] (u v : F),
      let f : Fin 4 → F := ![1, u, v, -1 - u - v]
      let H := deg (lineDiv qbar f)
      (∀ i, f i ≠ 0) → 0 < H → genus qbar F ≤ 1 →
        b * (2 * (genus qbar F : ℝ) - 2 + (marks qbar f).ncard) ≤ H →
          MvPolynomial.aeval ![u, v] Q = 0 := by
  classical
  have hD := minimal_four_term_exception.1.1 b hb
  obtain ⟨Q, hQ⟩ := hD.rational
  refine ⟨Q, fun h => hD.nonzero (by simpa [h] using hQ.symm), ?_⟩
  intro F _ _ _ _ u v f H hf hH hg hle
  by_contra hn
  have := functionFieldTheory.{0, 0} qbar
  have := heightMachine
  have := LowGenus.classification.{0, 0}
  have hvalue : MvPolynomial.aeval ![u, v] (equation b) ≠ 0 := by
    rw [← hQ, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
      ← IsScalarTower.algebraMap_eq, ← MvPolynomial.aeval_def]
    exact hn
  obtain ⟨E, hE, hexcess⟩ := necessity F f hf hH b hb hg hle
  obtain ⟨C, hupper⟩ := hD.upper 1 zero_lt_one
  have hreg : ∀ᶠ P : Place qbar F in cofinite, ∀ i, P.Reg (![u, v] i) :=
    eventually_all.mpr fun _ ↦ eventually_reg _
  have hunit : ∀ᶠ P : Place qbar F in cofinite, ∀ i, P.res (f i) ≠ 0 :=
    eventually_all.mpr fun i ↦ eventually_res_ne_zero (hf i)
  obtain ⟨P, ⟨hmem, hlt⟩, hr, hnr, hne⟩ :=
    ((hexcess (C * cost 1 E)).and_eventually
      (hreg.and (hunit.and (eventually_res_ne_zero hvalue)))).exists
  let x : Fin 2 → qbar := P.res ∘ ![u, v]
  have hcoords : P.res ∘ f = coords x := by
    have hu : P.Reg u := hr 0
    have hv : P.Reg v := hr 1
    have hsub := P.reg_sub (P.reg_neg.mpr P.reg_one) hu
    funext i
    fin_cases i <;> simp [f, coords, x, Function.comp_def, P.res_sub, hu, hv, hsub]
  have hx : U x := by
    unfold U
    rw [← hcoords]
    exact hnr
  have havoid : x ∈ (exceptional b)ᶜ := by
    rw [Set.mem_compl_iff, hD.union_eq]
    intro h
    exact hne ((P.res_mv hr (equation b)).trans h.2)
  change ∀ i, (P.res ∘ f) i ∈ E at hmem
  rw [hcoords] at hmem hlt
  exact hlt.not_ge (hupper E x hx havoid hmem)

end AbcDConjecture.Corvaja
