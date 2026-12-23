/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.MinimalExceptionStatement
public import AbcDConjecture.Vojta.Unbounded.Four.Minimality
public import AbcDConjecture.Vojta.Unbounded.HigherAbc.DegreeEstimate
public import AbcDConjecture.Vojta.Unbounded.LinearForms.UniformBound
import AbcDConjecture.Transcendence.Basic
import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.HeightMachine
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorTheory
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Classification
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.GenusTest
import AbcDConjecture.Vojta.Unbounded.Four.Necessity.ForcedCurves
import AbcDConjecture.Vojta.Unbounded.Four.Sufficiency.CurveEstimate
import AbcDConjecture.Vojta.Unbounded.Four.TripleBound
import AbcDConjecture.Vojta.Unbounded.HigherAbc.ThreeTerms

/-! # Four-term exception from the linear forms bound

Use the forms bound twice: its three-term specialization supplies the estimate on each good
curve, and its four-term specialization supplies an initial exceptional equation of bounded
degree. The low-genus test then identifies and computes the smallest exception on `qbar`.
-/

namespace AbcDConjecture.Vojta.Unbounded

open AbcDConjecture.Transcendence (qbar)
open Four

/-- A uniform linear-forms bound yields the minimal four-term exception and a computable
bound on its component degrees at each reciprocal precision. -/
public theorem minimalException_of_forms {d} (forms : LinearForms.UniformFormsBound d) :
    MinimalFourTermException ∧ DegreeBound (fun n ↦ d 3 4 (HigherAbc.prec 3 n)) := by
  have := functionFieldTheory.{0, 0} qbar
  have := heightMachine
  have := LowGenus.classification.{0, 0}
  have tr : Triple := triple (absoluteTriple_of_computableExceptionalDegree
    (computableExceptionalDegree_of_forms forms (n := 2) le_rfl))
  exact minimalException_of_curveBounds (suff tr) necessity
    (initial (computableExceptionalDegree_of_forms forms (n := 3) (by decide))) LowGenus.test_iff

end AbcDConjecture.Vojta.Unbounded
