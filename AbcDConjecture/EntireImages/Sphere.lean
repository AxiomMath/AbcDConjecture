/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.EntireImages.LocalLift
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.FinCases

/-! # The Riemann sphere as an entire image -/

public section

namespace AbcDConjecture.EntireImages

/-- There is an entire projective curve attaining every point of the Riemann sphere. -/
theorem exists_entire_sphere : ∃ f : ℂ → Projectivization ℂ (Fin 2 → ℂ),
    Green.IsHolomorphicCurve f ∧ Function.Surjective f := by
  let v (z : ℂ) : Fin 2 → ℂ := ![z ^ 2 + 1, z]
  have hv (z : ℂ) : v z ≠ 0 := by
    intro h
    have hz : z = 0 := congrFun h (1 : Fin 2)
    have h₀ : z ^ 2 + 1 = 0 := congrFun h (0 : Fin 2)
    simp [hz] at h₀
  refine ⟨fun z ↦ Projectivization.mk ℂ (v z) (hv z), ?_, ?_⟩
  · apply isHolomorphicCurve_of_local_lifts
    intro p
    refine ⟨v, ?_, Filter.Eventually.of_forall fun z ↦ ⟨hv z, rfl⟩⟩
    intro i
    have hid : AnalyticAt ℂ (fun z : ℂ ↦ z) p := analyticAt_id
    fin_cases i
    · exact (hid.fun_pow 2).fun_add analyticAt_const
    · exact hid
  · intro q
    induction q using Projectivization.ind with
    | h w hw =>
      by_cases h₁ : w 1 = 0
      · refine ⟨0, ?_⟩
        symm
        apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
        refine ⟨w 0, ?_⟩
        funext i
        fin_cases i
        · change w 0 * ((0 : ℂ) ^ 2 + 1) = w 0
          simp
        · change w 0 * 0 = w 1
          simp [h₁]
      · obtain ⟨z, hz⟩ := exists_quadratic_eq_zero (a := (1 : ℂ)) (b := -(w 0 / w 1))
          (c := 1) one_ne_zero (Complex.isSquare _)
        have hz' : z ^ 2 + 1 = (w 0 / w 1) * z := by
          apply sub_eq_zero.mp
          simpa only [pow_two, one_mul, neg_mul, ← sub_eq_add_neg, sub_add_eq_add_sub] using hz
        refine ⟨z, (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨z / w 1, ?_⟩⟩
        funext i
        fin_cases i
        · change z / w 1 * w 0 = z ^ 2 + 1
          rw [hz']
          simp only [div_mul_eq_mul_div₀, mul_comm z (w 0)]
        · exact div_mul_cancel₀ z h₁

end AbcDConjecture.EntireImages
