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
public import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.Degree
public import Mathlib.Computability.Primrec.Basic
import AbcDConjecture.Vojta.Unbounded.Four.ExceptionOfHeightBounds
import AbcDConjecture.Vojta.Unbounded.LinearForms.Bounds

/-! # The smallest exceptional equation for four terms -/

namespace AbcDConjecture.Vojta.Unbounded

/-- Degree-bound step for Input D (§10): the explicit four-term degree bound is
primitive recursive in the reciprocal precision. -/
public theorem primrec_four_term_degree_bound :
    Primrec (fun n ↦ LinearForms.JetCount.exceptionalDegree 3 4 (HigherAbc.prec 3 n)) :=
  LinearForms.JetCount.primrec_exceptionalDegree (Primrec.const 3) (Primrec.const 4)
    (show Primrec (HigherAbc.prec 3) from
      Primrec.nat_mul.comp (Primrec.const (100 * 3 ^ 2 * (3 + 1))) Primrec.succ)

/-- Input D (§10): the minimal four-term exceptional locus, computability of its equations,
and an explicit bound on the component degrees at each reciprocal precision. -/
public theorem minimal_four_term_exception :
    MinimalFourTermException ∧
      Four.DegreeBound (fun n ↦ LinearForms.JetCount.exceptionalDegree 3 4 (HigherAbc.prec 3 n)) :=
  minimalException_of_forms LinearForms.uniformFormsBound

end AbcDConjecture.Vojta.Unbounded
