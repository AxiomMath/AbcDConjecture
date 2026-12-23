/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Vojta.Comparison.Curves
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.OrderClosed

/-!
# Testing a curve slope against degree

On an integral curve, evaluation at the identity curve is nonnegative on the effective
cone. Thus a slope sampled on a closed section of a marked family bounds its degree
without requiring any extension of the inequality to arbitrary curve maps.
-/

open _root_.AlgebraicGeometry CategoryTheory
open scoped NNReal nonZeroDivisors

namespace AbcDConjecture.Vojta.Geometry.Mark

variable {X : Scheme.{0}} [IsIntegral X]

private theorem degree_nonneg_of_lineOf (facts : CurveFacts X) {D : X.IdealSheafData}
    {L : X.Modules} (h : LineOf D L) : 0 ≤ degree L := by
  obtain ⟨hl, s, hs⟩ := h
  have hn : s ≠ 0 := by
    intro eq
    obtain ⟨e, -, hreg⟩ := hs (genericPoint X)
    rw [eq, map_zero, map_zero] at hreg
    exact nonZeroDivisors.ne_zero hreg rfl
  rw [facts.section_deg L hl s hn]
  exact Int.natCast_nonneg _

/-- On a curve, pseudoeffectivity of `L - tH` implies the corresponding inequality
of actual (chosen, isomorphism-invariant) degrees. -/
public theorem degree_le_of_slope (dim : topologicalKrullDim X = 1) (facts : CurveFacts X)
    {L H : X.Modules} {t : ℝ} (ht : t ∈ slopes L H) :
    t * (degree H : ℝ) ≤ degree L := by
  let C : Curve X := ⟨X, inferInstance, dim, 𝟙 X, inferInstance⟩
  have eval (M : X.Modules) : numClass M C = (degree M : ℝ) :=
    congrArg Int.cast (Comparison.degree_iso ((Scheme.Modules.pullbackId X).app M))
  let T : Set (Curve X → ℝ) := {f | 0 ≤ f C}
  have hcl : IsClosed T := isClosed_le continuous_const (continuous_apply C)
  have hspan : (Submodule.span ℝ≥0
      (numClass '' {M : X.Modules | ∃ D, IsEffectiveCartier D ∧ LineOf D M}) :
      Set (Curve X → ℝ)) ⊆ T := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨M, ⟨D, -, hM⟩, rfl⟩ := hf
      change 0 ≤ numClass M C
      rw [eval]
      exact_mod_cast degree_nonneg_of_lineOf facts hM
    | zero => exact le_refl (0 : ℝ)
    | add f g _ _ hf hg => exact add_nonneg (show 0 ≤ f C from hf) (show 0 ≤ g C from hg)
    | smul a f _ hf => exact mul_nonneg a.coe_nonneg (show 0 ≤ f C from hf)
  have hh : numClass L - t • numClass H ∈ T := closure_minimal hspan hcl ht.2
  change 0 ≤ numClass L C - t * numClass H C at hh
  rwa [eval, eval, sub_nonneg] at hh

end AbcDConjecture.Vojta.Geometry.Mark
