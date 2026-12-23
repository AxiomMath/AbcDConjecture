/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Statements
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Vojta.Comparison.Positivity
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Geometry.Numerical.CurveDegree
import Mathlib.Algebra.Module.NatInt
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Closure

/-!
# Effective classes in the pseudoeffective cone

A nonnegative multiple of the numerical class of an effective line bundle lies in the native
pseudoeffective cone, since a regular section on an integral scheme cuts out an effective
Cartier divisor. Clearing denominators then gives rational members of the native slope set.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry (IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open scoped NNReal

namespace AbcDConjecture.Vojta.Geometry.Numerical

open Bridge (sheaf)

variable {X : Scheme.{0}} [IsIntegral X] {L H : Line X}

/-- Nonnegative multiples of an effective framed class are pseudoeffective. -/
theorem mem_of_eff_smul (h : Eff L) (r : ℝ) (hr : 0 ≤ r) :
    r • Vojta.numClass (sheaf L) ∈ Vojta.pseudoeff X := by
  have hc := (Comparison.represents_sheaf L).eff_iff_cartier.mp h
  apply subset_closure
  exact (Submodule.span ℝ≥0 _).smul_mem (⟨r, hr⟩ : ℝ≥0)
    (Submodule.subset_span ⟨sheaf L, hc, rfl⟩)

variable {k : Type} [Field k] [IsAlgClosed k]
variable (π : X ⟶ Spec (.of k)) [IsProjective π]
include π

/-- Dividing the numerical class of an effective power recovers the class of the original line. -/
theorem mem_of_qEff_smul (h : QEff L) (r : ℝ) (hr : 0 ≤ r) :
    r • Vojta.numClass (sheaf L) ∈ Vojta.pseudoeff X := by
  obtain ⟨n, hn, h⟩ := h
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he := mem_of_eff_smul h (r / n) (div_nonneg hr hn'.le)
  rwa [numClass_pow π, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_mul_cancel₀ _ hn'.ne'] at he

/-- A rationally effective tensor quotient supplies a rational member of the native slope set. -/
theorem mem_slopes {a b : ℕ} (hb : 0 < b) (h : QEff (L ^ b / H ^ a)) :
    (a : ℝ) / b ∈ Vojta.slopes (sheaf L) (sheaf H) := by
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  refine ⟨div_nonneg (Nat.cast_nonneg _) hb'.le, ?_⟩
  have he := mem_of_qEff_smul π h (b : ℝ)⁻¹ (inv_nonneg.mpr hb'.le)
  rwa [numClass_div π, numClass_pow π, numClass_pow π,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hb'.ne', one_smul, ← div_eq_inv_mul] at he

/-- An effective rational slope is bounded above by the supremum of the native slope set. -/
theorem le_threshold {a b : ℕ}
    (hlub : IsLUB (Vojta.slopes (sheaf L) (sheaf H)) (sSup (Vojta.slopes (sheaf L) (sheaf H))))
    (hb : 0 < b) (h : QEff (L ^ b / H ^ a)) :
    (a : ℝ) / b ≤ sSup (Vojta.slopes (sheaf L) (sheaf H)) :=
  hlub.1 (mem_slopes π hb h)

end AbcDConjecture.Vojta.Geometry.Numerical
