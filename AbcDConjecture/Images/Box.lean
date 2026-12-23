/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.FourTermImage
public import AbcDConjecture.Identities.RootCount
public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
public import AbcDConjecture.Transcendence.Arith.Galois
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
import AbcDConjecture.Geometry.Plane.ImageDescent
import AbcDConjecture.Geometry.Plane.ImageField
import AbcDConjecture.Vojta.Unbounded.FieldTerms
import AbcDConjecture.Vojta.Unbounded.Four.MinimalException
import AbcDConjecture.Vojta.Unbounded.Four.MinimalExceptionStatement
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.ZeroLEOne

/-! # Parametrized curves and the smallest field-uniform exception (Remark 6.2) -/

namespace AbcDConjecture

open Transcendence (qbar)
open Transcendence.Arith (projectiveHeight)
open Vojta.Unbounded.Four

/-- The exceptional-box bounds in Remark 6.2. High-slope parametrized images pass
the genus-zero test. The box suffices for a bound over `ℚ`, but its minimality conclusion
requires a bound simultaneous over all number fields. -/
public theorem imageBox (c : ℝ) (hc : 1 < c) :
    (∀ x : Fin 4 → Polynomial qbar, IsNonconstantPolynomialRelation x →
      c * ((geometricRootCount x : ℝ) - 2) ≤ (maxCoordinateDegree x : ℝ) →
      ∃ s : Curve, fourTermImageIdeal x = s.ideal ∧ s.g = 0 ∧
        c * ((s.r : ℝ) - 2) ≤ (s.m : ℝ)) ∧
    (∃ A : ℝ, ∀ x : Fin 2 → qbar, U x → x ∉ exceptional c →
      (∀ i, coords x i ∈ (⊥ : IntermediateField ℚ qbar)) →
      projectiveHeight (coords x) ≤ c * rad (⊥ : IntermediateField ℚ qbar) (coords x) + A) ∧
    Closed (exceptional c) ∧ Estimate c (exceptional c)ᶜ ∧
    (∀ Z, Closed Z → Estimate c Zᶜ → exceptional c ⊆ Z) := by
  have hbox := Vojta.Unbounded.minimal_four_term_exception.1.1 c hc
  refine ⟨?_, ?_, hbox.closed, hbox.upper, hbox.minimal⟩
  · intro x hx hcx
    obtain ⟨s, hs, -⟩ := Plane.image_field x hx
    obtain ⟨hg, d, hd, hD, hN⟩ := Plane.image_descent x hx s hs
    have hD' : (maxCoordinateDegree x : ℝ) = (d : ℝ) * (s.m : ℝ) := by
      exact_mod_cast hD
    have hN' : (d : ℝ) * ((s.r : ℝ) - 2) ≤ (geometricRootCount x : ℝ) - 2 := by
      exact_mod_cast hN
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    -- Cancel the cover degree rather than either logarithmic mark count.
    refine ⟨s, hs, hg, le_of_mul_le_mul_left ?_ hd'⟩
    rw [mul_left_comm (d : ℝ) c, ← hD']
    exact (mul_le_mul_of_nonneg_left hN' (le_trans zero_le_one hc.le)).trans hcx
  · let E := (⊥ : IntermediateField ℚ qbar)
    obtain ⟨C, hC⟩ := hbox.upper 1 zero_lt_one
    exact ⟨C * Vojta.Unbounded.cost 1 E, fun x hx hgood hmem ↦ hC E x hx hgood hmem⟩

end AbcDConjecture
