/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.Algorithm.Computability
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.FirstOrderTest
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import AbcDConjecture.Vojta.Unbounded.Four.Algorithm.GenusAndMarks
import AbcDConjecture.Transcendence.ACF.QuantifierElimination
import AbcDConjecture.Transcendence.Eff.DNF
import AbcDConjecture.Transcendence.Eff.Exact
import AbcDConjecture.Transcendence.Geo.SA.EffEnum
import AbcDConjecture.Vojta.Unbounded.Four.Algorithm.Completeness
import AbcDConjecture.Vojta.Unbounded.Four.Algorithm.CurveEncoding
import AbcDConjecture.Transcendence.Eff.QE
import AbcDConjecture.Transcendence.Effective.AlgebraicNormalization
import AbcDConjecture.Transcendence.Geo.SA.EffBaseStep

/-! # Computing the exceptional-curve equations

For a rational coefficient greater than one, the computable degree bound and the first-order genus
and mark tests decide completeness of a candidate list. The output consists of isolating-interval
codes and satisfies the rational product equation. No computable height constants are required.
-/

namespace AbcDConjecture.Vojta.Unbounded.Four
open Algorithm MvPolynomial AbcDConjecture.Transcendence AbcDConjecture.Transcendence.Effective

/-- Given the geometric characterization and a computable degree bound, compute the rational
product equation and its list of normalized factors over the algebraic closure. -/
public theorem algorithm
    (bad : ℝ → Set Poly)
    (charac : ∀ c : ℝ, 1 < c → ∀ p : Poly, p ∈ bad c ↔ PlaneCurve p ∧
      ∃ g r : ℕ, g ≤ 1 ∧ r ≤ 4 * p.totalDegree ∧
        LowGenus.test g p.totalDegree r p ∧ c * (2 * (g : ℝ) - 2 + r) ≤ p.totalDegree)
    (fin : ∀ c, 1 < c → (bad c).Finite)
    (rat : ∀ c, 1 < c → ∃ q : MvPolynomial (Fin 2) ℚ,
      q.map (algebraMap ℚ qbar) = ∏ᶠ p ∈ bad c, p)
    (deg : ∃ d : ℕ → ℕ, Computable d ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ c : ℝ, 1 + 1 / n ≤ c → ∀ p ∈ bad c, p.totalDegree ≤ d n) :
    CanCompute (AlgEquiv.refl : qbar ≃ₐ[ℚ] qbar) bad := by
  have := EffQE.assemblyStep
  have := DNF.assemblyStepQE
  have := EffBaseStep.assemblyStep
  have := ESATheory.assemblyStep
  have := EnumQbar.assemblyStep
  have := AbcDConjecture.Transcendence.ACF.Logic.assemblyStep
  apply canCompute_of_check bad fin rat AlgNormalization.assemblyStep
  refine check_of_bound bad criterion ?_ effective_criterion (bound_of_reciprocal bad deg)
  rintro c hc _ p rfl
  rw [charac _ (by exact_mod_cast hc), criterion]
  apply and_congr_right
  intro _
  refine ⟨?_, ?_⟩
  · rintro ⟨g, r, hg, hr, h, hc⟩
    refine ⟨g, hg, r, hr, h, (Rat.cast_le (K := ℝ)).mp ?_⟩
    push_cast
    exact hc
  · rintro ⟨g, hg, r, hr, h, hc⟩
    refine ⟨g, r, hg, hr, h, ?_⟩
    have hc' := (Rat.cast_le (K := ℝ)).mpr hc
    push_cast at hc'
    exact hc'

end AbcDConjecture.Vojta.Unbounded.Four
