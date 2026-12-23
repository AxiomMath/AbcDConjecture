/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.ACF.Core
public import AbcDConjecture.Transcendence.ACF.Defs
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Transcendence.Eff.Core
import AbcDConjecture.Transcendence.ACF.Algebra
import AbcDConjecture.Transcendence.ACF.SymbolicPolynomial
import AbcDConjecture.Transcendence.Eff.Tactic
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.FirstOrderTest
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import AbcDConjecture.Vojta.Unbounded.Four.Algorithm.NormalizedPolynomials

/-!
# Symbolic description of the low-genus and mark tests
-/

noncomputable section
namespace AbcDConjecture.Vojta.Unbounded.Four.Algorithm

open AbcDConjecture.Transcendence.Effective AbcDConjecture.Transcendence.ACF
open AbcDConjecture.Transcendence (qbar)
open LowGenus

@[local effect]
private lemma sd_empty : Can (constSym World.alg (![] : Fin 0 → qbar)) := by
  eff_intro' Γ
  acf_rep
  eff_intro i
  eff_abort
  exact Fin.elim0 i

@[local effect]
private lemma sd_vector : Can (INPUT n : ℕ, mapper₂ World.alg
    (fun (x : qbar) (y : Fin n → qbar) => Matrix.vecCons x y)) := by
  eff_intro' n Γ x y
  acf_rep
  eff_intro i
  beta_reduce
  eff_cases h : i = 0
  · eff
  · rw [h, Matrix.cons_val_zero]
    acf_eff
  · rw [← Fin.succ_pred i h, Matrix.cons_val_succ]
    acf_eff

variable [Logic]

attribute [local effect] sd_mv_irreducible sd_mv_monic

@[local effect]
private lemma sd_plane : Can (mapper World.alg PlaneCurve) := by
  eff_intro' Γ p
  acf_via Irreducible p ∧ MonomialOrder.lex.Monic p ∧
    ∃ x, U x ∧ MvPolynomial.eval x p = 0
  · unfold U coords
    acf_eff
  · exact propext ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.irr, h.monic, h.meets⟩⟩

@[local effect]
private lemma sd_ev :
    Can (INPUT (g m : ℕ), mapper₂ World.alg (@ev qbar _ g m)) := by
  unfold ev wt term Valid
  acf_eff

@[local effect]
private lemma sd_on : Can (INPUT g : ℕ, ALL (Γ : Scene World.alg)
    (a b : qbar) (p : Fin 3 → qbar), arity Γ ⟶ₑ sd Γ a ⟶ₑ sd Γ b ⟶ₑ sd Γ p ⟶ₑ
    sd Γ (On g a b p)) := by
  unfold On
  acf_eff

@[local effect]
private lemma sd_test :
    Can (INPUT (g m r : ℕ), mapper World.alg (@test qbar _ g m r)) := by
  unfold test Conditions Source Function.Injective
  acf_eff

/-- Predicate as a function of the degree. Intended on equations
of degree `m`. -/
@[expose] public def criterion (c : ℚ) (m : ℕ) (p : Poly) : Prop :=
  PlaneCurve p ∧
  ∃ g : ℕ, g ≤ 1 ∧
  ∃ r : ℕ, r ≤ 4 * m ∧ test g m r p ∧ c * (2 * (g : ℚ) - 2 + r) ≤ m

/-- The bounded numerical criterion is decidable symbolically on a bivariate equation. -/
public theorem effective_criterion :
    Can (INPUT (c : ℚ) (m : ℕ), mapper World.alg (criterion c m)) := by
  unfold criterion
  acf_eff

end AbcDConjecture.Vojta.Unbounded.Four.Algorithm
