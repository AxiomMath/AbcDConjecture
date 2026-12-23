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
public import AbcDConjecture.Transcendence.Eff.Core
public import AbcDConjecture.Transcendence.Eff.MoreData
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import AbcDConjecture.Transcendence.ACF.SymbolicPolynomial
import AbcDConjecture.Transcendence.Eff.Tactic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Symbolic tests for normalized curve equations
-/

public section
noncomputable section
namespace AbcDConjecture.Vojta.Unbounded.Four.Algorithm
open MvPolynomial AbcDConjecture.Transcendence.Effective AbcDConjecture.Transcendence.ACF

variable [Logic]

@[local effect] private lemma sd_mv_isUnit :
    Can (ALL (w : World) (I : Type) [ERep I],
      finData I ⟶ₑ mapper w (fun p : MvPolynomial I w.K => IsUnit p)) := by
  eff_intro' w I Γ p
  acf_via ∃ q, q.totalDegree ≤ 0 ∧ p * q = 1
  · acf_eff
  · apply propext
    beta_reduce
    rw [isUnit_iff_exists_inv]
    refine ⟨fun ⟨q,_,h⟩ => ⟨q,h⟩, fun ⟨q,h⟩ => ⟨q,?_,h⟩⟩
    have hn : p * q ≠ 0 := by rw [h]; exact one_ne_zero
    have hd := totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
    rw [h,totalDegree_one] at hd
    omega

/-- Irreducibility can be tested using factors of degree bounded by the input support. -/
@[local effect] lemma sd_mv_irreducible :
    Can (ALL (w : World) (I : Type) [ERep I],
      finData I ⟶ₑ mapper w (fun p : MvPolynomial I w.K => Irreducible p)) := by
  eff_intro' w I Γ p
  eff_obtain s hs := Mv.support w Γ I p
  · eff
  let d := s.sup Finsupp.degree
  eff_have : getE d
  · unfold d; eff
  acf_via p ≠ 0 ∧ ¬IsUnit p ∧
    ∀ a, a.totalDegree ≤ d → ∀ b, b.totalDegree ≤ d → p = a*b → IsUnit a ∨ IsUnit b
  · acf_eff
  · have hd : p.totalDegree ≤ d :=
      (Mv.totalDegree_le_iff ..).mpr (fun i hi => Finset.le_sup (hs hi))
    apply propext
    constructor
    · rintro ⟨hne,h,u⟩
      refine ⟨h,fun {a b} e => ?_⟩
      rw [e] at hne hd
      rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at hd
      exact u a (by omega) b (by omega) e
    · exact fun hp => ⟨hp.ne_zero,hp.not_isUnit,fun _ _ _ _ h => hp.isUnit_or_isUnit h⟩

open scoped MonomialOrder

omit [Logic] in
@[local effect] private lemma eff_lex_le :
    Can (INPUT n : ℕ, INPUT a b : Fin n →₀ ℕ, getE (a ≼[MonomialOrder.lex] b)) := by
  eff_intro n a b
  rw [← not_lt, MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
  simp only [ofLex_toLex]
  eff

/-- Test monicity using pairwise comparisons inside a known
finite superset of the symbolic support. -/
lemma sd_mv_monic :
    Can (ALL w : World, INPUT n : ℕ,
      mapper w (fun p : MvPolynomial (Fin n) w.K => MonomialOrder.lex.Monic p)) := by
  eff_intro' w n Γ p
  eff_obtain s hs := Mv.support w Γ (Fin n) p
  · eff
  acf_via ∃ i ∈ s, p.coeff i = 1 ∧ ∀ j ∈ s, p.coeff j ≠ 0 → j ≼[MonomialOrder.lex] i
  · acf_eff
  · apply propext
    let m : MonomialOrder (Fin n) := .lex
    constructor
    · rintro ⟨i, _, hi, max_i⟩
      have hi' : i ∈ p.support := mem_support_iff.mpr (ne_of_eq_of_ne hi one_ne_zero)
      have : i = m.degree p :=
        m.toSyn.injective ((m.le_degree hi').antisymm (m.degree_le_iff.mpr
          (fun j hj => max_i j (hs hj) (mem_support_iff.mp hj))))
      rw [this] at hi
      exact hi
    · intro hp
      exact ⟨_, hs ((m.degree_mem_support_iff p).mpr hp.ne_zero), hp,
        fun j _ hj => m.le_degree (mem_support_iff.mpr hj)⟩

end AbcDConjecture.Vojta.Unbounded.Four.Algorithm
