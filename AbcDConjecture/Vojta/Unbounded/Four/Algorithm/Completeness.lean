/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.Algorithm.CurveEncoding
public import AbcDConjecture.Transcendence.ACF.Core
public import AbcDConjecture.Transcendence.ACF.Defs
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Transcendence.Eff.Core
public import AbcDConjecture.Transcendence.Eff.GaloisSpec
import AbcDConjecture.Transcendence.ACF.SymbolicPolynomial
import AbcDConjecture.Transcendence.ACF.ClosedFormulas
import AbcDConjecture.Transcendence.Eff.Search
import AbcDConjecture.Transcendence.Eff.Tactic
import AbcDConjecture.Transcendence.Effective.StandardCode

/-!
# Checking a list for completeness

An effective algebraic test (`ACF.mapper`) decides the condition at a given degree, and an
algorithm bounds the degrees to test.
-/

noncomputable section
namespace AbcDConjecture.Vojta.Unbounded.Four.Algorithm

open MvPolynomial AbcDConjecture.Transcendence
open AbcDConjecture.Transcendence.Effective AbcDConjecture.Transcendence.ACF

local notation "PK" => MvPolynomial (Fin 2) qbar

variable [EnumQbar] [Logic]

omit [EnumQbar] in
@[local effect 0] private lemma sd_literal :
    Can (ALL (Γ : Scene World.alg), INPUT x : qbar, sd Γ x) := by
  eff_intro Γ x
  eff_apply Logic.sd_const World.alg Γ x
  eff

@[local effect 0] private lemma sd_literal_poly :
    Can (ALL (Γ : Scene World.alg), INPUT p : PK, sd Γ p) := by
  eff_intro Γ p
  acf_rep
  eff_split
  · eff_use p.support
    · eff
    · exact le_rfl
  acf_eff

omit [EnumQbar] in
@[local effect] private lemma sd_exact_degree :
    Can (INPUT d : ℕ, mapper World.alg (fun p : PK => p.totalDegree = d)) := by
  eff_intro' d Γ p
  acf_via p.totalDegree ≤ d ∧ (d = 0 ∨ ¬ p.totalDegree ≤ d - 1)
  · acf_eff
  · apply propext; omega

/-- Decide list completeness by checking all equations in the given degree bound. -/
public lemma check_of_bound
    (bad : ℝ → Set PK)
    (criterion : ℚ → ℕ → PK → Prop)
    (hcri : ∀ (c : ℚ), 1 < c → ∀ m p, p.totalDegree = m →
      (p ∈ bad c ↔ criterion c m p))
    (test : Can (INPUT (c : ℚ)(m : ℕ), mapper World.alg (criterion c m)))
    (bound : Can (INPUT c : ℚ, ALL _ : 1 < c,
      FIND d : ℕ, ∀ p ∈ bad c, p.totalDegree ≤ d)) :
    Can (INPUT c : ℚ, ALL _ : 1 < c, INPUT ps, getE (Exhausts bad c ps)) := by
  eff_intro c hc ps
  eff_obtain d hd := bound c hc
  · eff
  eff_via
    (∀ p ∈ ps, p.totalDegree ≤ d) ∧
    ∀ m, m ≤ d → ∀ p : PK, p.totalDegree ≤ m → p.totalDegree = m →
      ((∃ q ∈ ps, p = q) ↔ criterion c m p)
  · eff_apply (Closed.decide (RingHom.id qbar))
    acf_eff
  · apply propext
    simp only [↓existsAndEq, and_true]
    refine ⟨fun ⟨h, h'⟩ p => ?_, fun h => ?_⟩
    · by_cases hp : p.totalDegree ≤ d
      · rw [h' p.totalDegree hp p le_rfl rfl, hcri c hc p.totalDegree p rfl]
      · exact iff_of_false (fun a => hp (h p a)) (fun a => hp (hd p a))
    · exact ⟨fun p hp => hd p ((h p).mp hp),
        fun m _ p _ he => (h p).trans (hcri c hc _ p he)⟩

omit [EnumQbar] [Logic] in
/-- A computable degree bound at ratios `1+1/n`, valid also with larger
ratios, suffices as input. -/
public lemma bound_of_reciprocal
    (bad : ℝ → Set PK)
    (b : ∃ d : ℕ → ℕ, Computable d ∧ ∀ n : ℕ, 1 ≤ n → ∀ c : ℝ, 1 + 1 / n ≤ c →
      ∀ p ∈ bad c, p.totalDegree ≤ d n) :
    Can (INPUT c : ℚ, ALL _ : 1 < c,
      FIND d : ℕ, ∀ p ∈ bad c, p.totalDegree ≤ d) := by
  obtain ⟨d, h, hb⟩ := b
  have : Eff d := eff_iff_computable.mpr h
  eff_intro c hc
  eff_obtain n hn : FIND n : ℕ, 1 ≤ n ∧ 1 + 1 / n ≤ c
  · eff_search
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hc)
      refine ⟨n+1, Nat.succ_pos _, ?_⟩
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    · eff
    · eff
  eff_use d n
  · eff
  · apply hb _ hn.1
    have h' : ((1 + 1 / n : ℚ) : ℝ) ≤ c := Rat.cast_le.mpr hn.2
    push_cast at h'
    exact h'

end AbcDConjecture.Vojta.Unbounded.Four.Algorithm
